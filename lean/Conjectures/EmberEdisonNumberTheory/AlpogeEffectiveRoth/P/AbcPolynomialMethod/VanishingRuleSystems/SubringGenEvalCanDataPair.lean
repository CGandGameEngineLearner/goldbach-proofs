module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.ElimInrGe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellBoxCounting.AppIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def SubringGenEvalCanData.Pair (S : SubringGenEvalCanData dep) (Z : S.Ω.Sub Unit) (b : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) : Prop :=
  (∃ z T θ, (aevalEqZero_3 dep T).Nonempty ∧ Z = S.subInProof_73 z T θ ∧ b = S.submoduleDep_11 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittCoordinatePolynomials.elimInr dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.subInProof_74 ω γ ∧ b = S.submoduleDep_12 ω γ
private theorem evalIdentity_200 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : submoduleInProof_6 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [submoduleInProof_6.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [submoduleInProof_6.eval, ih, ih', inf]

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) (b b' : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))
private theorem subDepIdentity_6 : S.subDep t (b ⊔ b') = S.subDep t b ⊔ S.subDep t b' := by
  rw [subDep, Submodule.map_sup, singleIdentityIdentity_5, subDep, subDep]
private theorem subDepIdentity_7 : S.subDep t (b ⊓ b') = S.subDep t b ⊓ S.subDep t b' := by
  rw [subDep, Submodule.map_inf _ S.h.bas.equivFun.injective, singleIdentityIdentity_3, subDep, subDep]
private theorem finrankIdentity_7 : rank (S.subDep t b) = Module.finrank (intermediateFieldAlgebraicClosure S.p) b * rank (S.oneLeValuation t) := by
  rw [subDep, singleIdentityEqFinrank, LinearEquiv.finrank_map_eq]
private theorem finrankEqDep_2 :
    Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N) = Fintype.card (toLexInProof S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem cardPos : 0 < Fintype.card (toLexInProof S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittCoordinatePolynomials.finsuppWeight] using S.valuePos_7⟩⟩
private theorem cardNonneg_6 : 0 ≤ finrankInProof b b' ∧ finrankInProof b b' ≤ Fintype.card (toLexInProof S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (intermediateFieldAlgebraicClosure S.p) b' : ℝ) ≤ Module.finrank (intermediateFieldAlgebraicClosure S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (intermediateFieldAlgebraicClosure S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexInProof S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrankEqDep_2)
  rw [finrankInProof]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (intermediateFieldAlgebraicClosure S.p) b')]
private theorem analyticAtFinrank {e : ℝ} (total : |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤ e) :
    |finrankInProof b b' * rank (S.oneLeValuation t) -
      S.X.analyticAtInProof S.P * (finrankInProof b b' / Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexInProof S.p dep S.P.N) := Nat.cast_pos.2 S.cardPos
  obtain ⟨low, high⟩ := S.cardNonneg_6 b b'
  have factor : finrankInProof b b' * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P * (finrankInProof b b' / Fintype.card (toLexInProof S.p dep S.P.N)) =
      finrankInProof b b' / Fintype.card (toLexInProof S.p dep S.P.N) *
        (Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P) := by
    field_simp
  rw [S.finrankEqDep_2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end SubringGenEvalCanData

theorem SubringGenEvalCanData.relEqEval (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) {α : Type}
    (b : α → Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) (x y : submoduleInProof_6 α) :
    RealValuedLattice.rel (x.eval fun a => S.subDep t (b a)) (y.eval fun a => S.subDep t (b a)) =
      finrankInProof (x.eval b) (y.eval b) * rank (S.oneLeValuation t) := by
  rw [evalIdentity_200 (S.subDepIdentity_6 t) (S.subDepIdentity_7 t), evalIdentity_200 (S.subDepIdentity_6 t) (S.subDepIdentity_7 t), RealValuedLattice.relEqSub_2, ← S.subDepIdentity_6,
    subCardEq, subCardEq, S.finrankIdentity_7, S.finrankIdentity_7, finrankInProof, sub_mul]

private theorem DepCondition_6.depGt {Q Q' : SubringGenEvalCanData dep → ℝ → Prop} (h : DepCondition_6 dep Q) (h' : DepCondition_6 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    DepCondition_6 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', hDep_13, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ hDep_13, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem SubringGenEvalCanData.analyticAtBound (S : SubringGenEvalCanData dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtInProof S.P ≤ C' * S.P.ε * S.X.analyticAtInProof S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]

private theorem subDepLeMax (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.idealMvPowerSeries S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (depLeAnalyticAt dep C₀).depGt (elimInrGe dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.analyticAtBound le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.analyticAtBound le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem forAllDataGtPair (dep : ι → ℕ) : DepCondition_6 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : submoduleInProof_6 α),
    (x.ForAllDataInProof fun a => S.Pair (Z a) (b a)) → (y.ForAllDataInProof fun a => S.Pair (Z a) (b a)) →
    |RealValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.analyticAtInProof S.P * (finrankInProof (x.eval b) (y.eval b) /
      Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))| ≤ C * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := appIdentity_2 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((subDepLeMax dep C₀).depGt (zBound dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.analyticAtBound le)).depGt (disjointUnionImpl dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.analyticAtBound le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.analyticAtBound le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨encodeBound, addBound_58⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have uniformMordellCountSharpEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) (addBound_58 t ht)
    (hx.mono fun a => encodeBound t ht _ _) (hy.mono fun a => encodeBound t ht _ _)
  have finrankDim_2 := S.analyticAtFinrank t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtInProof S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := by exact_mod_cast (oneBound_17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at uniformMordellCountSharpEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankInProof (x.eval b) (y.eval b) * rank (S.oneLeValuation t)) _
    _ ≤ 5 * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (C * S.P.ε * S.X.analyticAtInProof S.P) + (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (C * S.P.ε * S.X.analyticAtInProof S.P) :=
      add_le_add uniformMordellCountSharpEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
