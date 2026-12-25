module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0

section State
variable {K : Type} [Field K] {M N P : FiniteMassSubmoduleSystem.{0} K}
def orderHomMapLe (M : FiniteMassSubmoduleSystem.{0} K) : FiniteMassSubmoduleSystem.LaxHom M M where
  app _ _ := OrderHom.id
  rank_app _ _ _ := rfl
  app_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  app_directSum _ _ := rfl
def mapLeMono (d : FiniteMassSubmoduleSystem.LaxHom M N) (d' : FiniteMassSubmoduleSystem.LaxHom N P) : FiniteMassSubmoduleSystem.LaxHom M P where
  app ι _ := (d'.app ι).comp (d.app ι)
  rank_app ι _ A := (d'.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, d'.app_top]
  map_le t A := (d'.map_le t _).trans ((d'.app _).mono (d.map_le t A))
  le_comap t B := ((d'.app _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, d'.app_directSum]
theorem leComapEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (d' : FiniteMassSubmoduleSystem.LaxHom N P) (x) :
    (mapLeMono d d').mapFiltration x = d'.mapFiltration (d.mapFiltration x) := rfl

structure MvPolynomialSmallAevalIsLeftData (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : FiniteMassSubmoduleSystem.{0} K
  d : FiniteMassSubmoduleSystem.LaxHom M N
  topInProof : ∀ g ∈ 𝒢, L2Filtration.IsOpposite (d.mapFiltration g.1) (d.mapFiltration g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def MvPolynomialSmallAevalIsLeftData.init (h : ∀ g ∈ 𝒢, L2Filtration.IsOpposite g.1 g.2) : MvPolynomialSmallAevalIsLeftData 𝒢 := ⟨M, orderHomMapLe M, h⟩
theorem MvPolynomialSmallAevalIsLeftData.initEqX (h : ∀ g ∈ 𝒢, L2Filtration.IsOpposite g.1 g.2) (x) : (MvPolynomialSmallAevalIsLeftData.init h).d.mapFiltration x = x := rfl

theorem MvPolynomialSmallAevalIsLeftData.continuousContinuousEq (σ : MvPolynomialSmallAevalIsLeftData 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : L2Filtration.PairingsCancelOnSteps n n' x) :
    σ.d.mapFiltration (x ⊞₂ n) = σ.d.mapFiltration x ⊞₂ σ.d.mapFiltration n ∧ σ.d.mapFiltration (x ⊞₂ n') = σ.d.mapFiltration x ⊞₂ σ.d.mapFiltration n' :=
  have h₁ := matrixIdentity_36 σ.d (σ.topInProof _ h) hx
  ⟨antisymmMatrixBoundEq σ.d h₁.2.1.le, antisymmMatrixBoundEq σ.d h₁.2.2.le⟩

theorem MvPolynomialSmallAevalIsLeftData.matrixIdentity_320 (σ : MvPolynomialSmallAevalIsLeftData 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, L2Filtration.PairingsCancelOnSteps g.1 g.2 V) :
    ∃ τ : MvPolynomialSmallAevalIsLeftData 𝒢, (∀ x y, conePairing (σ.d.mapFiltration x) (σ.d.mapFiltration y) ≤ conePairing (τ.d.mapFiltration x) (τ.d.mapFiltration y)) ∧
      (∀ z, conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration V) = conePairing (σ.d.mapFiltration z) (σ.d.mapFiltration V)) ∧
      ∀ z x, conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration x ⊞₂ τ.d.mapFiltration V) =
        conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration x) + conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration V) := by
  obtain ⟨N, c, V', hc⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv σ.N (σ.d.mapFiltration V)
  have topInProof : ∀ g ∈ 𝒢, L2Filtration.IsOpposite ((mapLeMono σ.d c).mapFiltration g.1) ((mapLeMono σ.d c).mapFiltration g.2) := fun g hg => by
    rw [leComapEq, leComapEq]
    exact (topDistIdentity hc (σ.topInProof g hg) (matrixIdentity_36 σ.d (σ.topInProof g hg) (hV g hg)).1).1
  refine ⟨⟨N, mapLeMono σ.d c, topInProof⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [leComapEq]
  · exact matrixBound_10 c _ _
  · exact hc.lowIdentity _
  · exact IdealIndRenameBindData.matrixBound hc.topInProof ((hc.topInProof.sEqStep _).1 (hc.comapBound (σ.d.mapFiltration x)))
      ((hc.topInProof.sEqStep _).1 (hc.comapBound (σ.d.mapFiltration z)))

theorem stepInProof {L : Type*} [CompleteRankLattice L] {n n' x y : L2Filtration L} (h : L2Filtration.IsOpposite n n') (hx : L2Filtration.PairingsCancelOnSteps n n' x)
    (hy : L2Filtration.PairingsCancelOnSteps n n' y) : L2Filtration.PairingsCancelOnSteps n n' (x ⊞₂ y) :=
  (h.sEqStep _).2 (IdealIndRenameBindData.box h ((h.sEqStep _).1 hx) ((h.sEqStep _).1 hy))
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def evalEqZero_13 : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def onePointZMod_36 : OnePoint (ZMod p) → FpDual p
  | OnePoint.infty => coordFunctional p 1
  | (_ : ZMod p) => coordFunctional p 0
theorem oneIdentity_185 (s : OnePoint (ZMod p)) : pointCovector s (evalEqZero_13 s) = 1 := by
  induction s using OnePoint.rec <;> simp [pointCovector, evalEqZero_13]
theorem valueNeZero_113 (s : OnePoint (ZMod p)) : pointCovector s (evalEqZero_13 s) ≠ 0 := by
  rw [oneIdentity_185]; exact one_ne_zero
theorem valueNeZero_135 (s : OnePoint (ZMod p)) : evalEqZero_13 s ≠ 0 := fun h => valueNeZero_113 s (by rw [h, map_zero])
theorem valueEqZero_139 (s : OnePoint (ZMod p)) : pointCovector s (pointVector s) = 0 := iffSubgroupZModAtTop.2 rfl
theorem zModIdentity_16 : pointVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [pointVector]

theorem existsOnePointRec (s : OnePoint (ZMod p)) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = pointVector s ∧ g.1 (e p 1) = evalEqZero_13 s ∧ toLinearMapOnePoint g (coordFunctional p 1) = pointCovector s := by
  have hf : IsNonzeroFinitelySupported p (onePointZMod_36 s) := by induction s using OnePoint.rec <;> exact eventuallyGtAtTopMono _
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![pointVector s, evalEqZero_13 s] ![onePointZMod_36 s, pointCovector s]
    (fun i => by fin_cases i; exacts [hf, linearMapZeroApply s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [onePointZMod_36, pointCovector, pointVector, evalEqZero_13])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def onePointZMod_29 (s : OnePoint (ZMod p)) : eventuallyFixingGL p := (existsOnePointRec s).choose
theorem onePointZModEq (s : OnePoint (ZMod p)) : (onePointZMod_29 s).1 (e p 0) = pointVector s := (existsOnePointRec s).choose_spec.1
theorem onePointZModEq_2 (s : OnePoint (ZMod p)) : (onePointZMod_29 s).1 (e p 1) = evalEqZero_13 s := (existsOnePointRec s).choose_spec.2.1
theorem finsuppLapplyIdentity_8 (s : OnePoint (ZMod p)) : toLinearMapOnePoint (onePointZMod_29 s) (coordFunctional p 1) = pointCovector s :=
  (existsOnePointRec s).choose_spec.2.2

theorem submoduleIdentity_76 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {pointVector s, evalEqZero_13 s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem linearIndependentZMod_9 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (coordFunctional p 0) h, by simpa using congrArg (coordFunctional p 1) h⟩

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
theorem submoduleIdentityEqvEq (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)) : X.V = X.F (pointVector s) ⊞₂ X.F (evalEqZero_13 s) :=
  X.smulEqCongEq linearIndependentZMod_9 (submoduleIdentity_76 s)
theorem boxIdentityBoxConditionEq {X Y : PointHyperplaneModel a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (valueNeZero_3 0), h.F (valueNeZero_3 1)]
theorem flatMemEq (t : ℝ≥0) (X : PointHyperplaneModel a) : (t • X).V = t • X.V := (boxIdentity t _ _).symm
theorem topParEq {X Y Z : PointHyperplaneModel a} (h : IsBoxSum X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have topInProof : ∀ i, L2Filtration.IsOpposite (Y.f i) (Y.h i) := fun i => Y.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp)
  have par : ∀ {W : PointHyperplaneModel a}, Compatible W Y → ∀ i j, IdealIndRenameBindData (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((topInProof i).sEqStep _).1 (hW.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have indepInProof_41 : ∀ i, IdealIndRenameBindData (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => IdealIndRenameBindData.box (topInProof i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (valueNeZero_3 0), h.F (valueNeZero_3 1),
    ← IdealIndRenameBindData.elimInProof (topInProof 1) (IdealIndRenameBindData.box (topInProof 1) (par h.1 1 0) (par Y.topConstSmul 1 0)) (par h.1 1 1),
    ← IdealIndRenameBindData.elimInProof (topInProof 1) (indepInProof_41 1) (par Y.topConstSmul 1 0), boxMidIdentityEq (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← IdealIndRenameBindData.elimInProof (topInProof 0) (par h.1 0 1) (par h.1 0 0), boxMidIdentityEq (X.f 1)]
theorem distLeReal_2 {X Y : PointHyperplaneModel a} (h : Compatible X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, X.powIdentity_12 (valueNeZero_3 1), Y.powIdentity_12 (valueNeZero_3 1),
      h.matrixEqIntegral (valueNeZero_3 1)]
  rw [V, V]
  linarith [distBound (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem setoidEqPow (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)) : radius (X.pointFiltration s) ^ 2 = radius (X.f 0) ^ 2 / 2 := by
  rw [← matrixEqPow, X.topConstSmul.matrixIdentity_87, ite_eq_left rfl, pairing, matrixEqPow]
end Frames

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
