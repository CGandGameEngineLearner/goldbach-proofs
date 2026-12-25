module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.FinSrc

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open PointHyperplaneModel

theorem iEqJ_10 {G : Type} [Group G] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action G M} {b : Action G N} {i j : SubAppZModLeComapData a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := SubmoduleSystem.Hom.ext h
  rfl

theorem denseRangeGe (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, LogbPrimePrimeCondition p m (l n) := by
  have dense : Dense {l : ℝ≥0 | LogbPrimePrimeCondition p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((countableGe (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem sqEqSqValueNonneg {σ : SubringGenEvalCanData K p} {Y P γ δ} (hY : σ.SrcCompatAevalIffTgtData Y γ) (hP : σ.SrcCompatAevalIffTgtData P δ) (hc : Compatible Y P) (hu : P.IsStarExtremal)
    (h : ExpSymCondition (σ.B.ofWeight γ) (σ.B.ofWeight δ)) : ExpSymCondition Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (valueNonneg _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = completionIdentity Y P ^ 2
  rw [σ.powIdentity_51 hY, ← σ.B.powIdentity_49 σ.S.tgt.one, h.eq, completionIdentityEqPow h.compat, completionIdentityEqPow hc, (hY.aevalIff_3.topBoxCondition hP.aevalIff_3 hc).2,
    hY.aevalIff_3.1, hP.aevalIff_3.1, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq]

structure Over (σ τ : SubringGenEvalCanData K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.topNullCondition E.i
  coneAckMembershipNe : ∀ γ, τ.B.ofWeight γ = (σ.B.ofWeight γ).topNullCondition E.i'
theorem overPush (σ : SubringGenEvalCanData K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.evalIdentityFinrankBoundEq σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.hasImpl {σ τ : SubringGenEvalCanData K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.SrcCompatAevalIffTgtData Y γ) :
    τ.SrcCompatAevalIffTgtData (Y.topNullCondition E.i) γ :=
  ⟨h.X ▸ (iffSetoidMatrix E.i).2 hY.compat, h.coneAckMembershipNe γ ▸ E.nullCondition hY.aevalIff_3⟩

theorem extIdentity (s : ℕ → SubringGenEvalCanData K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : SubringGenEvalCanData K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : PointHyperplaneModel (s n).S.src.a), (Y.topNullCondition (E n).i).topNullCondition (L (n + 1)).i = Y.topNullCondition (L n).i := by
  obtain ⟨T, L, hL⟩ := extEqApp (fun n => (s n).S) E
  have src : ∀ n (Y : PointHyperplaneModel (s n).S.src.a), (Y.topNullCondition (E n).i).topNullCondition (L (n + 1)).i = Y.topNullCondition (L n).i := fun n Y =>
    congrArg Y.topNullCondition (iEqJ_10 (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : PointHyperplaneModel (s n).S.tgt.a), (Y.topNullCondition (E n).i').topNullCondition (L (n + 1)).i' = Y.topNullCondition (L n).i' := fun n Y =>
    congrArg Y.topNullCondition (iEqJ_10 (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact overPush _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.coneAckMembershipNe, (h n).coneAckMembershipNe, tgt]⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
