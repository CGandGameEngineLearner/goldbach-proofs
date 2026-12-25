module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.FinsuppSingleEqSubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open RadialMetricAction IsCompleteCAT0 Module
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem finsuppSupportedMonoLe {d d' : ℕ} (h : d ≤ d') : coordSubspace p d ≤ coordSubspace p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem supportIff_3 {d : ℕ} {v : FpSpace p} : v ∈ coordSubspace p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem finsuppSingleMemSupportedMem {i d : ℕ} (h : i < d) : e p i ∈ coordSubspace p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem vMembership_8 (v : FpSpace p) : ∀ᶠ d in atTop, v ∈ coordSubspace p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => supportIff_3.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance instZMod (d : ℕ) : Module.Finite (ZMod p) (coordSubspace p d) := by
  rw [coordSubspace, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem linearMapIdentity_4 {d : ℕ} {BsImpl : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d) {φ : FpDual p} {v : FpSpace p}
    (hvImpl : v ∈ BsImpl) (hφ : φ v ≠ 0) : BsImpl ⊔ LinearMap.ker φ ⊓ coordSubspace p d = coordSubspace p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ BsImpl := BsImpl.smul_mem _ hvImpl
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def finrankZMod (BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) : ℝ :=
  (finrank (ZMod p) BsImpl + finrank (ZMod p) finrankZModSubmodule - 2 * finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p))) *
    Real.log p

abbrev RangeImageMonoCondition (j d : ℕ) (u : W.M.F) : Prop := IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) u
theorem RangeImageMonoCondition.mono {d d' : ℕ} {u : W.M.F} (h : RangeImageMonoCondition j d u) (hd : d ≤ d') : RangeImageMonoCondition j d' u :=
  IsFixedByStabilizer.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem RangeImageMonoCondition.box {d : ℕ} {u u' : W.M.F} (h : RangeImageMonoCondition j d u) (h' : RangeImageMonoCondition j d u') : RangeImageMonoCondition j d (u ⊞₂ u') :=
  (submoduleMatrixIsClosed _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem indepRangeImage (d : ℕ) : Indep (evenForm (basisVec d : VectorModPow p j)) (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
  refine indepInProof (I := {coordIndex (p ^ (j + 1)) (evenEmbedding d)}) (I' := coordIndices (p ^ (j + 1)) evenEmbedding d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [evenForm, basisVec, finsuppEqCoord, coordVar]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (evenEmbedding.injective (congrArg Prod.snd e))
theorem zModNeZero_2 (d : ℕ) : reduceModP (basisVec d : VectorModPow p j) ≠ 0 := fun e =>
  (isUnitIffZMod (p := p) (n := j) 1).1 isUnit_one (by simpa [reduceModP] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d₀ d : ℕ}
include h hG
theorem onePoint_26 (hB : BsImpl ≤ coordSubspace p d) : RangeImageMonoCondition j d (subspaceFiltration G BsImpl d) := (matrixNonneg_2 h hG hB).2.1
private theorem eqvReflLeSucc_2 (d : ℕ) : IsPolarToInvariants (G.up (j + 1) (evenForm (basisVec d))) ∧ IsFixedByStabilizer (evenForm (basisVec d : VectorModPow p j)) (G.up (j + 1) (evenForm (basisVec d))) :=
  have eqvRefl := (hG.matrixGtIndicatorBase h j.le_succ).1
  ⟨eqvRefl.isCentered _ (submoduleZMod_15 (zModNeZero_2 d)), eqvRefl.eqv.aevalEqU (submoduleZMod_15 (zModNeZero_2 d))⟩

theorem onePointIdentity_30 (hB : BsImpl ≤ coordSubspace p d₀) {u : W.M.F} (hu : RangeImageMonoCondition j d₀ u) (hd : d₀ ≤ d) :
    conePairing (subspaceFiltration G BsImpl d) u = conePairing (subspaceFiltration G BsImpl d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (finsuppSupportedMonoLe hd)
    have hN := eqvReflLeSucc_2 h hG d
    have := (distIdentity_2 (indepRangeImage d) hN.1 (x' := 0) (fun q _ => (matrixEqZero_2 q).le) (by simpa using hN.1) hN.2
      (submoduleMatrixIsClosed _).1.zero (onePoint_26 h hG hB') (hu.mono hd)).2.1
    rw [onePointIdentity_6 h hG hB', boxMidIdentityEq, ← ih]
    simpa using this

theorem onePointIdentity_28 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) {u u' : W.M.F} (hu : RangeImageMonoCondition j d₀ u) (hu' : RangeImageMonoCondition j d₀ u')
    (e : subspaceFiltration G BsImpl d₀ ⊞₂ u = subspaceFiltration G finrankZModSubmodule d₀ ⊞₂ u') (hd : d₀ ≤ d) : subspaceFiltration G BsImpl d ⊞₂ u = subspaceFiltration G finrankZModSubmodule d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := eqvReflLeSucc_2 h hG d
    have step : ∀ {BsImpl : Submodule (ZMod p) (FpSpace p)} {u : W.M.F}, BsImpl ≤ coordSubspace p d₀ → RangeImageMonoCondition j d₀ u →
        subspaceFiltration G BsImpl (d + 1) ⊞₂ u = G.up (j + 1) (evenForm (basisVec d)) ⊞₂ (subspaceFiltration G BsImpl d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (finsuppSupportedMonoLe hd)
      rw [onePointIdentity_6 h hG hB, (distIdentity_3 (indepRangeImage d) hN.1 hN.2 (onePoint_26 h hG hB) (hu.mono hd)).2,
        boxMidIdentityEq (subspaceFiltration G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem distEqFinrankZMod_3 (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) : dist (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d) = √(finrankZMod BsImpl finrankZModSubmodule) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := subspaceFiltration G BsImpl d)), integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, (matrixEqFinrank h hG hB hB).1,
    (matrixEqFinrank h hG hB' hB').1, (matrixEqFinrank h hG hB hB').1, inf_idem, inf_idem, finrankZMod]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem finrankZModNonneg (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) : 0 ≤ finrankZMod BsImpl finrankZModSubmodule := by
  have : Module.Finite (ZMod p) BsImpl := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) finrankZModSubmodule := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) : ℝ) ≤ finrank (ZMod p) BsImpl :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) : ℝ) ≤ finrank (ZMod p) finrankZModSubmodule :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem rangeRenamingEqMul (hB : BsImpl ≤ coordSubspace p d₀) (hd : d₀ ≤ d) : conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d₀) = d₀ * (j * windowMass η) := by
  rw [← onePointEqRangeRenaming h hG, onePointIdentity_30 h hG bot_le (onePoint_26 h hG hB) hd, (matrixEqFinrank h hG bot_le hB).1]
  simp
theorem rangeRenamingIdentity (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d₀ ⊞₂ subspaceFiltration G finrankZModSubmodule d₀) = conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d₀) + conePairing (coordBoxSum G d) (subspaceFiltration G finrankZModSubmodule d₀) := by
  rw [rangeRenamingEqMul h hG hB hd, rangeRenamingEqMul h hG hB' hd, ← onePointEqRangeRenaming h hG,
    onePointIdentity_30 h hG bot_le ((onePoint_26 h hG hB).box (onePoint_26 h hG hB')) hd, onePointEqRangeRenaming h hG, matrixIdentity_129 h hG hB hB',
    rangeRenamingEqMul h hG hB le_rfl, rangeRenamingEqMul h hG hB' le_rfl]
theorem onePointIdentity_10 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) (hd : d₀ ≤ d) :
    subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀ = subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ coordBoxSum G d ∧
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀) = conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d) + conePairing (coordBoxSum G d) (subspaceFiltration G finrankZModSubmodule d₀) := by
  have hS := sup_le hB hB'
  have e : subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀ = coordBoxSum G d ⊞₂ subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ := by
    rw [← onePointEqRangeRenaming h hG]
    exact onePointIdentity_28 h hG hB bot_le (onePoint_26 h hG hB') (onePoint_26 h hG hS)
      (by rw [(matrixEqFinrank h hG hB hB').2, finSuccEquivGtScalarColumnImage, boxMidIdentityEq]) hd
  have self : ∀ x w : W.M.F, conePairing x (x ⊞₂ w) = conePairing x x + conePairing x w := fun x w => by
    rw [conePairing, distIdentity_4, powEqMatrix, matrixEqPow]; ring
  refine ⟨e.trans (boxMidIdentityEq _ _), ?_⟩
  rw [e, self, rangeRenamingEqMul h hG hS hd, rangeRenamingEqMul h hG hB' hd, rangeRenamingEqMul h hG (hB.trans (finsuppSupportedMonoLe hd)) le_rfl]
  nth_rw 2 [← onePointEqRangeRenaming h hG]
  rw [rangeRenamingEqMul h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem subgroupSubalgebra_2 (d : ℕ) : stableGL.ActsBelow (1 : stableGLModPow p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem valueEqZero_363 (d₀ : ℕ) : hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀ ⊞₂ Vf G d₀ = 0 :=
  (boxMidIdentityEq _ _).trans (supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1
theorem eqOrNeElim_2 (hB : BsImpl ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    L2Filtration.PairingsCancelOnSteps (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) (subspaceFiltration G BsImpl d) := (supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).2.2.2.1 BsImpl d hB hd
theorem onePoint_20 (hB : BsImpl ≤ coordSubspace p d₀) (hd : d₀ ≤ d) : RadialMetricAction.IdealIndRenameBindData (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) (Vf G d₀) (subspaceFiltration G BsImpl d) :=
  RadialMetricAction.IdealIndRenameBindData.symm (((supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1.sEqStep _).1 (eqOrNeElim_2 h hG hB hd))
theorem onePointIdentity_9 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) =
      conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d₀) + conePairing (subspaceFiltration G BsImpl d) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) :=
  RadialMetricAction.IdealIndRenameBindData.matrixBound (valueEqZero_363 h hG d₀) (onePoint_20 h hG hB' le_rfl) (onePoint_20 h hG hB hd)
theorem onePointEqZero (hB : BsImpl ≤ finrankZModSubmodule) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := onePoint_20 h hG hA hd
  rw [Vf, onePointIdentity_30 h hG hA (onePoint_26 h hG le_rfl) hd, (matrixEqFinrank h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [onePointIdentity_9 h hG hA hB' hd, onePointIdentity_30 h hG hA (onePoint_26 h hG hB') hd, (matrixEqFinrank h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
