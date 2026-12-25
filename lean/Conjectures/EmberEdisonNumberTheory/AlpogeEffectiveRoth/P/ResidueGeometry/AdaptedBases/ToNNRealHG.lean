module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ProjectiveLinePencils.MemMid

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] {η l : ℝ}

def onePointSubfield_7 {n : ℕ} (x y : PrimePowerFiltrationRule W n) (X Y : MixedSampleSpace → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointZMod_8 (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def onePointSubfield_6 {n : ℕ} (x y : PrimePowerFiltrationRule W n) (X Y : MixedSampleSpace → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointZMod_8 (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def zMod_38 {n : ℕ} (x y : PrimePowerFiltrationRule W n) (X Y : MixedSampleSpace → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem unfoldEqInProof_9 (σ : mixedRenamingGroup) (a b c : W.M.F) (v : OnePoint (PrimeFieldClosure p)) :
    σ • onePointZMod_8 a b c v = onePointZMod_8 (σ • a) (σ • b) (σ • c) v := by
  unfold onePointZMod_8
  split_ifs <;> rfl

theorem toNNRealZMod (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (j : ℕ) {X Y : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal (pairVariables X Y)) :
    let x := PrimePowerFiltrationRule.mul (lo η l).toNNReal (L.G (j + 1))
    let y := PrimePowerFiltrationRule.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_7 x y X Y) = submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_6 x y X Y) ∧
      ∀ s : ZMod p, dist (frobeniusLimit p (onePointZMod_3 p) (onePointSubfield_7 x y X Y) (onePointEmbedding p s)) (zMod_38 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * windowMass η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.isCenteredEquivariant.eqv
  have eyImpl : Eqv y := (O.liftGtAdd h hG _).isCenteredEquivariant.eqv
  obtain ⟨σ, eXImpl, mvPolynomialInProof_12⟩ := OnePointIcoTheory.algebraicNumbersEqConj hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => InftyIsDenseTheory.eXImpl p j ω + c * InftyIsDenseTheory.mvPolynomialInProof_12 p j ω := fun c => by
    rw [ex σ _ (hE.addGt (c * ·)).computableGt, InftyIsDenseTheory.eXImpl, InftyIsDenseTheory.mvPolynomialInProof_12, ← eXImpl, ← mvPolynomialInProof_12]
    rfl
  have cellsInProof_27 := sum 1
  simp only [one_mul] at cellsInProof_27
  refine ⟨InftyIsDenseTheory.submoduleIdentity_37 fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨isAlgebraicInProof_2, hSubtypeRangeIdentity⟩ := InftyIsDenseTheory.mvPolynomialMid h hG hx (.inl hs)
    obtain ⟨hBotIdentity, hInl_4⟩ := InftyIsDenseTheory.mvPolynomialSubgroupZMod h hG hx (.inl hs)
    simp only [InftyIsDenseTheory.actGt_5, onePointSubfield_7, onePointSubfield_6, unfoldEqInProof_9, isometrySmulLipschitzWithEq, ex σ _ hE.computableGt, ex σ _ hE.snd, eyImpl σ _ hE.snd, cellsInProof_27, eXImpl, mvPolynomialInProof_12]
    exact O.uIdentity_3 h hG isAlgebraicInProof_2 hBotIdentity (hSubtypeRangeIdentity.trans hInl_4.symm)
  · rw [← dist_smul σ]
    simp only [InftyIsDenseTheory.actGt_5, onePointSubfield_7, zMod_38, unfoldEqInProof_9, isometrySmulLipschitzWithEq, ex σ _ hE.computableGt, ex σ _ hE.snd, eyImpl σ _ hE.snd, cellsInProof_27, sum, eXImpl, mvPolynomialInProof_12]
    exact InftyIsDenseTheory.toNNRealDist_2 h hG hx s

end ArithmeticProofFramework.PrimePowerModules
