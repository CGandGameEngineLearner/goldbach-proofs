import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b

/- Specialization by vanishing variance. Modified from openai/math, Copyright OpenAI contributors, Apache-2.0,
   25d68c071b4859f800ddbe07a3d51f37830104d2, BSD/RADCOM/C04/Eval/Specialization.lean.
   This lemma isolates the moment argument, independently of the existence of a law. -/
open MeasureTheory Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace EvalReduction
variable {Ω : Type 1} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

theorem constant_of_moments {g : Ω → ℝ} (cg : Continuous g) {m : ℝ}
    (avg : (∫ ω, g ω ∂μ) = m) (second : (∫ ω, g ω ^ 2 ∂μ) = m ^ 2) (ω : Ω) :
    g ω = m := by
  have integr {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact
  have c : Continuous fun x => (g x - m) ^ 2 := (cg.sub continuous_const).pow 2
  have e : (∫ x, (g x - m)^2 ∂μ) = 0 := by
    simp_rw [show ∀ x : ℝ, (x-m)^2 = x^2 - (2*m)*x + m^2 from fun _ => by ring]
    rw [integral_add, integral_sub, integral_const_mul, integral_const, second, avg,
        probReal_univ, one_smul]
    · ring
    all_goals apply integr; fun_prop
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integr c),
      c.ae_eq_iff_eq μ continuous_zero] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun e ω))

theorem specialization {W : Coh} (v : W.Place) (L : Ω → W.C.LocLen)
    {A : W.C.Ob} {R : W.G.Cut} {s : ℝ}
    (cont : ∀ U, Continuous fun ω => L ω U)
    (mean : ∀ {X : W.C.Ob} {U : W.C.Cut}, v.Local X → U ≤ X.full →
      (∫ ω, L ω U ∂μ) = W.charge U / v.weight)
    (localRed : v.Local (v.red s A))
    (localSquare : v.Local (v.red s A * v.red s A))
    (le : v.spec s A R ≤ (v.red s A).full)
    (leSq : v.spec s A R * v.spec s A R ≤ (v.red s A * v.red s A).full)
    (charge : W.charge (v.spec s A R) = v.weight * s * len R)
    (square : W.charge (v.spec s A R * v.spec s A R) = len R * W.charge (v.spec s A R))
    (rect : ∀ ω, L ω (v.spec s A R) ^ 2 = s * L ω (v.spec s A R * v.spec s A R))
    (ω : Ω) : L ω (v.spec s A R) = s * len R := by
  have hw := v.pos.ne'
  refine constant_of_moments μ (cont (v.spec s A R)) ?_ ?_ ω
  · rw [mean localRed le, charge]
    field_simp
  · simp_rw [rect]
    rw [integral_const_mul, mean localSquare leSq, square, charge]
    field_simp


/-- The two specialization fields follow simultaneously, including the zero-width case. -/
theorem specialization_fields {W : Coh} (v : W.Place) (L : Ω → W.C.LocLen)
    {A : W.C.Ob} {R : W.G.Cut} {s : ℝ} (hs : 0 ≤ s) (h : v.Dom A R)
    (cont : ∀ U, Continuous fun ω => L ω U)
    (mean : ∀ {X : W.C.Ob} {U : W.C.Cut}, v.Local X → U ≤ X.full →
      (∫ ω, L ω U ∂μ) = W.charge U / v.weight)
    (localRed : v.Local (v.red s A))
    (localSquare : v.Local (v.red s A * v.red s A))
    (le : v.spec s A R ≤ (v.red s A).full)
    (leSq : v.spec s A R * v.spec s A R ≤ (v.red s A * v.red s A).full)
    (charge : W.charge (v.spec s A R) = v.weight * s * len R)
    (chargeMul : ∀ {B U}, W.Bundle B → U ≤ (v.red s B).full →
      W.charge (v.spec s A R * U) = len R * W.charge U)
    (rect : ∀ ω, ∀ {B U}, W.Bundle B → U ≤ (v.red s B).full →
      L ω (v.spec s A R * U) = L ω (v.spec s A R) * L ω U / s)
    (redZero : ∀ B, (v.red 0 B).full = ⊥) (ω : Ω) :
    L ω (v.spec s A R) = s * len R ∧
      ∀ {B U}, W.Bundle B → U ≤ (v.red s B).full →
        L ω (v.spec s A R * U) = len R * L ω U := by
  have zero (e : s = 0) {B : W.C.Ob} {U : W.C.Cut} (u : U ≤ (v.red s B).full) (x : Ω) :
      L x U = 0 := by
    rw [e, redZero] at u
    rw [bot_unique u, (L x).zero]
  have diag (x : Ω) : L x (v.spec s A R) ^ 2 =
      s * L x (v.spec s A R * v.spec s A R) := by
    rcases hs.eq_or_lt with e | pos
    · rw [zero e.symm le x, ← e, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    · rw [rect x h.bundle le]
      field_simp
  have he := specialization μ v L cont mean localRed localSquare le leSq charge
    (chargeMul h.bundle le) diag ω
  refine ⟨he, ?_⟩
  intro B U b u
  rw [rect ω b u, he]
  rcases hs.eq_or_lt with e | pos
  · rw [zero e.symm u ω, mul_zero, mul_zero, zero_div]
  · field_simp

end EvalReduction

namespace EvalReduction
open Conjectures.Bsd.SeedC04 (EvalTheory)
noncomputable section

/- The remaining inputs are explicit. The two pointwise specialization fields
   and surjectivity of restriction are derived below. The common fields follow
   the verified EvalPack definition in ClosureExportRadcomC03ext3. -/
structure Model {W : Coh} (v : W.Place) where
  Ω : Type 1
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [haus : T2Space Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  L : Ω → W.C.LocLen
  local_full (ω) (X : W.C.Ob) : (L ω).Local X.full ↔ v.Local X
  cont (U) : Continuous fun ω => L ω U
  sep {ω₁ ω₂} :
    (∀ X, v.Local X → (L ω₁).obj X = (L ω₂).obj X) → ω₁ = ω₂
  average {X : W.C.Ob} {U} :
    v.Local X → U ≤ X.full → (∫ ω, L ω U ∂law) = W.charge U / v.weight
  tape (ω) {h} : 0 ≤ h → (L ω).obj (v.tape h) = h
  bundle_mul (ω) {A X} :
    W.Bundle A → v.Local X → (L ω).obj (A * X) = W.r A * (L ω).obj X
  mul_pos (ω) {X Y} :
    v.Local X → v.Local Y →
    0 < (L ω).obj X → 0 < (L ω).obj Y → 0 < (L ω).obj (X * Y)
  crosses (ω) : v.Crosses (L ω).obj

  rect (ω) {s A R B U} : 0 ≤ s → v.Dom A R → W.Bundle B → U ≤ (v.red s B).full →
    L ω (v.spec s A R * U) = L ω (v.spec s A R) * L ω U / s

structure Geometry {W : Coh} (v : W.Place) : Prop where
  redZero : ∀ B, (v.red 0 B).full = ⊥
  localRed {s A} : 0 ≤ s → W.Bundle A → v.Local (v.red s A)
  localSquare {s A} : 0 ≤ s → W.Bundle A → v.Local (v.red s A * v.red s A)
  leSq {s A R} : 0 ≤ s → v.Dom A R →
    v.spec s A R * v.spec s A R ≤ (v.red s A * v.red s A).full
  ordinary {s A R} : 0 ≤ s → W.Reg A R →
    v.spec s A R ≤ (v.red s A).full ∧
    W.charge (v.spec s A R) = v.weight * s * len R ∧
    ∀ {B U}, W.Bundle B → U ≤ (v.red s B).full →
      W.charge (v.spec s A R * U) = len R * W.charge U

instance modelTop {W : Coh} {v : W.Place} (p : Model v) : TopologicalSpace p.Ω := p.top
instance modelCompact {W : Coh} {v : W.Place} (p : Model v) : CompactSpace p.Ω := p.compact
instance modelT2 {W : Coh} {v : W.Place} (p : Model v) : T2Space p.Ω := p.haus
instance modelMeas {W : Coh} {v : W.Place} (p : Model v) : MeasurableSpace p.Ω := p.meas
instance modelBorel {W : Coh} {v : W.Place} (p : Model v) : BorelSpace p.Ω := p.borel
instance modelProb {W : Coh} {v : W.Place} (p : Model v) : IsProbabilityMeasure p.law := p.prob
instance modelRegular {W : Coh} {v : W.Place} (p : Model v) : p.law.Regular := p.regular
instance modelOpenPos {W : Coh} {v : W.Place} (p : Model v) : p.law.IsOpenPosMeasure := p.pos

variable {W : Coh} {v : W.Place}

theorem Model.fields (M : Model v) (G : Geometry v) (ω : M.Ω)
    {s A R} (hs : 0 ≤ s) (h : v.Dom A R) :
    M.L ω (v.spec s A R) = s * len R ∧
    ∀ {B U}, W.Bundle B → U ≤ (v.red s B).full →
      M.L ω (v.spec s A R * U) = len R * M.L ω U := by
  refine specialization_fields M.law v M.L hs h M.cont M.average
    (G.localRed hs h.bundle) (G.localSquare hs h.bundle) ?_ (G.leSq hs h)
    ?_ ?_ (fun x _ _ => M.rect x hs h) G.redZero ω
  · exact h.ok.elim (fun e => e.spec_le hs h.toHost) (fun r => (G.ordinary hs r).1)
  · exact h.ok.elim (fun e => e.charge_spec hs h.toHost) (fun r => (G.ordinary hs r).2.1)
  · intro B U b u
    exact h.ok.elim (fun e => e.charge_mul hs h.toHost b u)
      (fun r => (G.ordinary hs r).2.2 b u)

def Model.pack (M : Model v) (G : Geometry v) : v.EvalPack where
  Ω := M.Ω
  law := M.law
  L := M.L
  local_full := M.local_full
  cont := M.cont
  sep := M.sep
  average := M.average
  tape := M.tape
  bundle_mul := M.bundle_mul
  mul_pos := M.mul_pos
  crosses := M.crosses
  spec ω _ _ _ hs h := (M.fields G ω hs h).1
  spec_mul ω _ _ _ _ _ hs h := (M.fields G ω hs h).2

/-- The map argument uses compactness and full support, as in C04/Eval/Law.lean. -/
theorem assemble
    (G : ∀ {W : Coh} [W.Strict] (v : W.Place), Geometry v)
    (M : ∀ {W : Coh} [W.Strict] (v : W.Place), Model v)
    (compatible : ∀ {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
      (v : W.Place) (w : V.Place), F.Places v w →
      ∃ f : (M w).Ω → (M v).Ω, Continuous f ∧ (M w).law.map f = (M v).law ∧
        ∀ (ω : (M w).Ω) ⦃X U⦄, v.Local X → U ≤ X.full →
          (M v).L (f ω) U = (M w).L ω (F.c.cut U)) : EvalTheory := by
  refine ⟨fun {_} [_] v => (M v).pack (G v), ?_⟩
  intro W V hw hv F v w hp
  obtain ⟨f, cf, mapf, lenf⟩ := compatible F v w hp
  refine ⟨f, cf, mapf, ?_, lenf⟩
  have op := (isCompact_range cf).isClosed.isOpen_compl
  intro x
  change x ∈ Set.range f
  by_contra hx
  have pos := op.measure_pos (M v).law ⟨x,hx⟩
  rw [← mapf, Measure.map_apply cf.measurable op.measurableSet,
    Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty] at pos
  exact lt_irrefl _ pos


end
end EvalReduction
