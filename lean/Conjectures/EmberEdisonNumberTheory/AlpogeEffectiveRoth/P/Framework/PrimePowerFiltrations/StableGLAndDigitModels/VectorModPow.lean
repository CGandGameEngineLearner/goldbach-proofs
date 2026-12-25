module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Chart
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DirectionalUltralimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

def evenEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def submoduleSubfieldZMod_4 : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev VectorModPow (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev stableGLModPow (p j : ℕ) := stableGL (ZMod (p ^ (j + 1)))
abbrev evenForm (a : VectorModPow p j) : MixedSampleSpace → ZMod (p ^ (j + 1)) := linearForm _ evenEmbedding a
abbrev basisVec (l : ℕ) : VectorModPow p j := Finsupp.single l 1
abbrev column (g : stableGLModPow p j) (l : ℕ) : VectorModPow p j := g.1 (basisVec l)
def matrixZModSubgroupZMod (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : FamElimInrDepNilData := ⟨stableGLToRenaming _ ι g, {coordIndex (p ^ (j + 1)) (ι l)}⟩
def AddSubmonoidIsFormCondition (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (β : ℕ →₀ ℝ) : W.M.F :=
  boxSum β.support fun l => subMembership ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) (β l)
def columnBoxSum (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (s : Finset ℕ) : W.M.F := boxSum s fun l => G.up (j + 1) (evenForm (column g l))
def coordBoxSum (G : PrimePowerFiltrationRule W j) (d : ℕ) : W.M.F := columnBoxSum G 1 (Finset.range d)
def RenamingRangeImageCondition (p j d : ℕ) (σ : mixedRenamingGroup) : Prop :=
  Renaming σ.1 (coordIndices (p ^ (j + 1)) evenEmbedding d ∪ coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d) ∧ ∀ l < d,
    moveVar σ (coordVar (p ^ (j + 1)) (evenEmbedding l)) = (fun ω => coordVar (p ^ (j + 1)) (evenEmbedding l) ω + coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ω) ∧
    moveVar σ (coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l)) = coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l)
def SubmoduleDependsOnCondition_3 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, RenamingDisjointCondition I u ∧ ∀ l, coordIndex (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ∉ I
def SubmoduleDependsOnCondition (p j : ℕ) (u : W.M.F) : Prop := ∃ I, RenamingDisjointCondition I u ∧ ∀ l, coordIndex (p ^ (j + 1)) l ∉ I
def DependsOnSubgroupZModCondition (p j : ℕ) {Δ : Type} (Z : MixedSampleSpace → Δ) : Prop :=
  ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ ∀ l, coordIndex (p ^ (j + 1)) l ∉ I
def RangeImageTopCondition (d : ℕ) (g : stableGLModPow p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  SubmoduleDependsOnCondition_3 p j u ∧ L2Filtration.PairingsCancelOnSteps ((FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)).top W) (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, RenamingRangeImageCondition p j d σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β
def AtTopMatrixCondition (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, RangeImageTopCondition d g β u ∧ conePairing (coordBoxSum G d) u = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β)
def subInProof_15 (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) : Set W.M.F := closure {u | ∃ β, AtTopMatrixCondition G g β u}
theorem matrixZModIdentity_23 (W : ResidueGaussianGeometry p) (j : ℕ) : ∃ a : Action (stableGLModPow p j) W.M, ∀ g y, a.smul g y = stableGLToRenaming _ evenEmbedding g • y :=
  ⟨Action.comp ⟨W.act, W.rank_act⟩ (stableGLToRenaming _ evenEmbedding), fun _ _ => rfl⟩
def stableGLAction (W : ResidueGaussianGeometry p) (j : ℕ) : Action (stableGLModPow p j) W.M := (matrixZModIdentity_23 W j).choose
theorem subgroupZModEqMatrixZMod (g : stableGLModPow p j) (y : W.M.F) : (stableGLAction W j).smul g y = stableGLToRenaming _ evenEmbedding g • y := (matrixZModIdentity_23 W j).choose_spec g y

end ArithmeticProofFramework.ResidueGeometry
