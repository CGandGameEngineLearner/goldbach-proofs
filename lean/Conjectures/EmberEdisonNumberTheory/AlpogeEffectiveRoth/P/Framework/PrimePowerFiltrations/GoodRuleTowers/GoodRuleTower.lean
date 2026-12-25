module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LiftEqLab2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.AlgebIdentity

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l : ℝ}

def IsGoodStep (D : PrimeDigitModel W) (η l : ℝ) {j : ℕ} (G : PrimePowerFiltrationRule W j) (G' q : PrimePowerFiltrationRule W (j + 1)) : Prop :=
  ∃ O : LiftingModel D η l G, O.Lift 1 (windowIndicator η l) G' ∧ O.Lift (hiEndNNReal η l) (windowTent η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniformLocal L →
    dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem finrankEqSpan (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) :
    ∃ G' q, IsGoodRule D η l (j + 1) G' ∧ IsGoodStep D η l G G' q := by
  obtain ⟨O⟩ := massSubgroupZMod h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • lowDigitExtension G E := by
    have := (O.liftInProof_5 h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.liftEqLab h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.distLePow_6 h hG hq
  exact ⟨G', q, hG'.algebIdentity h hG, O, hG', hq, hρ⟩

structure GoodRuleTower (D : PrimeDigitModel W) (η l : ℝ) where
  G : ∀ j, PrimePowerFiltrationRule W j
  q : ∀ j, PrimePowerFiltrationRule W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, IsGoodRule D η l j (G j)
  step : ∀ j, IsGoodStep D η l (G j) (G (j + 1)) (q j)

theorem strictMonoEqUniv (h : IsAdmissibleWindow p η l) : Nonempty (GoodRuleTower D η l) := by
  choose casesZero q hg hs using fun (j : ℕ) (G : {G : PrimePowerFiltrationRule W j // IsGoodRule D η l j G}) => finrankEqSpan h G.2
  let S : ∀ j, {G : PrimePowerFiltrationRule W j // IsGoodRule D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, algebIdentity_2 h⟩ (fun j G => ⟨casesZero j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end ArithmeticProofFramework.ResidueGeometry
