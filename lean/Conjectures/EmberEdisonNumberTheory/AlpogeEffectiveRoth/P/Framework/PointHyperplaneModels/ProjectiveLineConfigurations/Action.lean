module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K]
structure Action (G : Type) [Group G] (M : FiniteMassSubmoduleSystem.{0} K) extends SubmoduleSystem.Action G M.toSubmoduleSystem where
  rank_hom_app : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((hom g).app ι S) = FiniteMassSubmoduleSystem.rank S
variable {G G' : Type} [Group G] [Group G'] {M N P : FiniteMassSubmoduleSystem.{0} K}
def Action.smul (a : Action G M) (g : G) (x : M.F) : M.F := FiniteMassSubmoduleSystem.mapFiltration (a.hom g) (a.rank_hom_app g Unit) x
def Action.comp (a : Action G M) (ρ : G' →* G) : Action G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  rank_hom_app g := a.rank_hom_app (ρ g)
@[simp] theorem Action.subAppEq (a : Action G M) (ρ : G' →* G) (g x) : (a.comp ρ).smul g x = a.smul (ρ g) x := rfl

structure ZModSubAppLeComapData (a : Action G M) (b : Action G N) extends FiniteMassSubmoduleSystem.LaxHom M N where
  zMod_5 : ∀ g ι [Fintype ι] (S : M.Sub ι), app ι ((a.hom g).app ι S) = (b.hom g).app ι (app ι S)
structure SubAppZModLeComapData (a : Action G M) (b : Action G N) where
  hom : M.toSubmoduleSystem.Hom N.toSubmoduleSystem
  logLeNatAbs : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (hom.app ι S) = FiniteMassSubmoduleSystem.rank S
  zMod_5 : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : Action G M} {b : Action G N} {c : Action G P}
def ZModSubAppLeComapData.linearMapIff (d : ZModSubAppLeComapData a b) (x : M.F) : N.F := d.toLaxHom.mapFiltration x
def SubAppZModLeComapData.linearMapIff (i : SubAppZModLeComapData a b) (x : M.F) : N.F := FiniteMassSubmoduleSystem.mapFiltration i.hom (i.logLeNatAbs Unit) x
theorem appIdentity_42 (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.directSum B) = (φ.app ι A).directSum (φ.app κ B) := φ.appIdentity_9 A B
def SubAppZModLeComapData.valueNonnegPolynomialLe (i : SubAppZModLeComapData a b) : ZModSubAppLeComapData a b where
  app ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  rank_app := i.logLeNatAbs
  app_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.app_map t A).ge
  le_comap t B := (i.hom.app_comap t B).le
  app_directSum A B := appIdentity_42 i.hom A B
  zMod_5 := i.zMod_5
@[simp] theorem SubAppZModLeComapData.appGt (i : SubAppZModLeComapData a b) (x) : i.valueNonnegPolynomialLe.linearMapIff x = i.linearMapIff x := rfl
def ZModSubAppLeComapData.trans (d : ZModSubAppLeComapData a b) (d' : ZModSubAppLeComapData b c) : ZModSubAppLeComapData a c where
  app ι _ := (d'.app ι).comp (d.app ι)
  rank_app ι _ A := (d'.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, d'.app_top]
  map_le t A := (d'.map_le t _).trans ((d'.app _).mono (d.map_le t A))
  le_comap t B := ((d'.app _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, d'.app_directSum]
  zMod_5 g ι _ S := by simp [d.zMod_5, d'.zMod_5]
@[simp] theorem ZModSubAppLeComapData.appEq (d : ZModSubAppLeComapData a b) (d' : ZModSubAppLeComapData b c) (x) :
    (d.trans d').linearMapIff x = d'.linearMapIff (d.linearMapIff x) := rfl
def SubAppZModLeComapData.trans (i : SubAppZModLeComapData a b) (i' : SubAppZModLeComapData b c) : SubAppZModLeComapData a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           app_map t A := by simp [i.hom.app_map, i'.hom.app_map]
           app_comap t A := by simp [i.hom.app_comap, i'.hom.app_comap] }
  logLeNatAbs ι _ S := (i'.logLeNatAbs ι _).trans (i.logLeNatAbs ι S)
  zMod_5 g ι _ S := by simp [i.zMod_5, i'.zMod_5]
@[simp] theorem SubAppZModLeComapData.appEq (i : SubAppZModLeComapData a b) (i' : SubAppZModLeComapData b c) (x) : (i.trans i').linearMapIff x = i'.linearMapIff (i.linearMapIff x) := rfl
def SubAppZModLeComapData.reflImpl (a : Action G M) : SubAppZModLeComapData a a where
  hom := { app ι _ := BoundedLatticeHom.id _, app_map _ _ := rfl, app_comap _ _ := rfl }
  logLeNatAbs _ _ _ := rfl
  zMod_5 _ _ _ _ := rfl
@[simp] theorem SubAppZModLeComapData.reflEqX (x) : (SubAppZModLeComapData.reflImpl a).linearMapIff x = x := rfl
def ZModSubAppLeComapData.finrankBound (d : ZModSubAppLeComapData a b) (ρ : G' →* G) : ZModSubAppLeComapData (a.comp ρ) (b.comp ρ) :=
  { d.toLaxHom with zMod_5 := fun g => d.zMod_5 (ρ g) }
def SubAppZModLeComapData.finrankBound (i : SubAppZModLeComapData a b) (ρ : G' →* G) : SubAppZModLeComapData (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, logLeNatAbs := i.logLeNatAbs, zMod_5 := fun g => i.zMod_5 (ρ g) }
@[simp] theorem ZModSubAppLeComapData.finrankBoundIdentity_6 (d : ZModSubAppLeComapData a b) (ρ : G' →* G) (x) : (d.finrankBound ρ).linearMapIff x = d.linearMapIff x := rfl
@[simp] theorem SubAppZModLeComapData.finrankBoundIdentity_6 (i : SubAppZModLeComapData a b) (ρ : G' →* G) (x) : (i.finrankBound ρ).linearMapIff x = i.linearMapIff x := rfl

theorem Action.xIdentity_9 (x : M.F) : a.smul 1 x = x := L2Filtration.ext (funext fun _ => a.one Unit _)
theorem Action.mulIdentity_47 (g h) (x : M.F) : a.smul (g * h) x = a.smul g (a.smul h x) :=
  L2Filtration.ext (funext fun _ => a.mul g h Unit _)
theorem ZModSubAppLeComapData.zModEq (d : ZModSubAppLeComapData a b) (g x) : d.linearMapIff (a.smul g x) = b.smul g (d.linearMapIff x) :=
  L2Filtration.ext (funext fun _ => d.zMod_5 g Unit _)
theorem SubAppZModLeComapData.zModEq (i : SubAppZModLeComapData a b) (g x) : i.linearMapIff (a.smul g x) = b.smul g (i.linearMapIff x) :=
  L2Filtration.ext (funext fun _ => i.zMod_5 g Unit _)
theorem subAppEq_2 (d : FiniteMassSubmoduleSystem.LaxHom M N) : N.mass = M.mass := by
  rw [FiniteMassSubmoduleSystem.mass, FiniteMassSubmoduleSystem.mass, ← d.rank_app Unit ⊤, d.app_top]
section repInProof_9
variable (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
theorem isometryCone_2 : Isometry (FiniteMassSubmoduleSystem.mapFiltration φ h) := FiniteMassSubmoduleSystem.isometryCone φ h
theorem matrixIdentity_20 (x y) : conePairing (FiniteMassSubmoduleSystem.mapFiltration φ h x) (FiniteMassSubmoduleSystem.mapFiltration φ h y) = conePairing x y := FiniteMassSubmoduleSystem.matrixIdentity_20 φ h x y
theorem coneIdentity_4 (x) : radius (FiniteMassSubmoduleSystem.mapFiltration φ h x) = radius x := (L2Filtration.matrixIdentity_18 _ _ _ x x).2
theorem coneIdentity (x y) : FiniteMassSubmoduleSystem.mapFiltration φ h (x ⊞₂ y) = FiniteMassSubmoduleSystem.mapFiltration φ h x ⊞₂ FiniteMassSubmoduleSystem.mapFiltration φ h y := FiniteMassSubmoduleSystem.coneIdentity φ h x y
theorem coneIdentity_2 (t : ℝ≥0) (x) : FiniteMassSubmoduleSystem.mapFiltration φ h (t • x) = t • FiniteMassSubmoduleSystem.mapFiltration φ h x := L2Filtration.lipschitzWithMkOneEq _ _ _ t x
theorem coneEqZero : FiniteMassSubmoduleSystem.mapFiltration φ h 0 = 0 := FiniteMassSubmoduleSystem.coneEqZero φ h
theorem coneIdentity_5 (x) : (FiniteMassSubmoduleSystem.mapFiltration φ h x).firstMoment = x.firstMoment := FiniteMassSubmoduleSystem.coneIdentity_5 φ h x
theorem coneEqApp_2 (S) : FiniteMassSubmoduleSystem.mapFiltration φ h (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement (φ.app Unit S) := L2Filtration.stepIdentityApplyIteEq _ _ _ S
theorem coneIdentity_6 (A x) : FiniteMassSubmoduleSystem.mapFiltration φ h (L2Filtration.truncate A x) = L2Filtration.truncate A (FiniteMassSubmoduleSystem.mapFiltration φ h x) :=
  L2Filtration.stepIdentityApplyIteEq_2 _ _ _ A x
theorem coneInProof_5 {x y} : L2Filtration.IsOpposite (FiniteMassSubmoduleSystem.mapFiltration φ h x) (FiniteMassSubmoduleSystem.mapFiltration φ h y) ↔ L2Filtration.IsOpposite x y := FiniteMassSubmoduleSystem.coneIff φ h
theorem coneInProof_4 {x y z} :
    L2Filtration.PairingsCancelOnSteps (FiniteMassSubmoduleSystem.mapFiltration φ h x) (FiniteMassSubmoduleSystem.mapFiltration φ h y) (FiniteMassSubmoduleSystem.mapFiltration φ h z) ↔ L2Filtration.PairingsCancelOnSteps x y z := by
  refine forall_congr' fun t => ?_
  rw [L2Filtration.PairingsCancelAt, L2Filtration.PairingsCancelAt, FiniteMassSubmoduleSystem.coneEqApp, ← coneEqApp_2 φ h, matrixIdentity_20, matrixIdentity_20]
end repInProof_9
section leComap
variable (d : FiniteMassSubmoduleSystem.LaxHom M N)
theorem matrixBound_10 (x y) : conePairing x y ≤ conePairing (d.mapFiltration x) (d.mapFiltration y) := (L2Filtration.matrixIdentity_18 _ _ _ x y).1
theorem matrixIdentityLipschitzWithEq (x) : radius (d.mapFiltration x) = radius x := (L2Filtration.matrixIdentity_18 _ _ _ x x).2
theorem lipschitzWithInProof_3 : LipschitzWith 1 d.mapFiltration := L2Filtration.lipschitzWithInProof _ (d.rank_app Unit) (d.app_top Unit)
theorem matrixEq (t : ℝ≥0) (x) : d.mapFiltration (t • x) = t • d.mapFiltration x := L2Filtration.lipschitzWithMkOneEq _ _ _ t x
theorem matrixAntisymmEq (x) : (d.mapFiltration x).firstMoment = x.firstMoment := L2Filtration.measurableSndEq _ _ _ x
theorem matrixAntisymmEq_2 (x) : (d.mapFiltration x).rankMeasure = x.rankMeasure := L2Filtration.stepIdentityEq _ _ _ x
theorem antisymmMatrixBoundEq {x y} (h : conePairing (d.mapFiltration x) (d.mapFiltration y) ≤ conePairing x y) : d.mapFiltration (x ⊞₂ y) = d.mapFiltration x ⊞₂ d.mapFiltration y :=
  L2Filtration.distIdentityEq _ _ _ x y (h.antisymm (matrixBound_10 d x y))
theorem matrixIdentityMatrixBound {x y} (h : L2Filtration.IsOpposite (d.mapFiltration x) (d.mapFiltration y)) : L2Filtration.IsOpposite x y := by
  obtain ⟨hn, hi, -⟩ := matrixIdentity_21 h
  rw [matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq] at hn
  rw [matrixIdentityLipschitzWithEq] at hi
  exact valueEqZero_68 hn (hi ▸ matrixBound_10 d x y)
theorem matrixIdentity_36 {x x' z} (h : L2Filtration.IsOpposite (d.mapFiltration x) (d.mapFiltration x')) (hz : L2Filtration.PairingsCancelOnSteps x x' z) :
    L2Filtration.PairingsCancelOnSteps (d.mapFiltration x) (d.mapFiltration x') (d.mapFiltration z) ∧ conePairing (d.mapFiltration z) (d.mapFiltration x) = conePairing z x ∧
      conePairing (d.mapFiltration z) (d.mapFiltration x') = conePairing z x' := by
  have h₀ := ((matrixIdentityMatrixBound d h).sEqStep z).1 hz
  have h₁ := h.matrixNonpos (d.mapFiltration z)
  have h₂ := matrixBound_10 d z x
  have h₃ := matrixBound_10 d z x'
  exact ⟨(h.sEqStep _).2 (by linarith), by linarith, by linarith⟩
end leComap
theorem matrixNonposMatrixIdentity {L : Type*} [CompleteRankLattice L] {x x' n n' : L2Filtration L} (hx : L2Filtration.IsOpposite x x') (hn : L2Filtration.IsOpposite n n')
    (h : L2Filtration.PairingsCancelOnSteps n n' x) (h' : L2Filtration.PairingsCancelOnSteps n n' x') : L2Filtration.PairingsCancelOnSteps x x' n ∧ L2Filtration.PairingsCancelOnSteps x x' n' := by
  have h₁ := (hn.sEqStep x).1 h
  have h₂ := (hn.sEqStep x').1 h'
  have h₃ := hx.matrixNonpos n
  have h₄ := hx.matrixNonpos n'
  rw [matrixIdentity x, matrixIdentity x] at h₁
  rw [matrixIdentity x', matrixIdentity x'] at h₂
  exact ⟨(hx.sEqStep n).2 (by linarith), (hx.sEqStep n').2 (by linarith)⟩

structure FamIsClosedIInterData (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : FiniteMassSubmoduleSystem.{0} K
  a : Action G M
  one : M.mass = 1
@[reducible] def FamIsClosedIInterData.finrankBound (O : FamIsClosedIInterData K G) (ρ : G' →* G) : FamIsClosedIInterData K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure MetricSpaceCountablePolynomialDep (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : FamIsClosedIInterData K G
  tgt : FamIsClosedIInterData K G
  d : ZModSubAppLeComapData src.a tgt.a
@[reducible] def MetricSpaceCountablePolynomialDep.finrankBound (S : MetricSpaceCountablePolynomialDep K G) (ρ : G' →* G) : MetricSpaceCountablePolynomialDep K G' := ⟨S.src.finrankBound ρ, S.tgt.finrankBound ρ, S.d.finrankBound ρ⟩
@[reducible] def FamIsClosedIInterData.dataAt (O : FamIsClosedIInterData K G) : MetricSpaceCountablePolynomialDep K G := ⟨O, O, (SubAppZModLeComapData.reflImpl O.a).valueNonnegPolynomialLe⟩
structure Ext (S T : MetricSpaceCountablePolynomialDep K G) where
  i : SubAppZModLeComapData S.src.a T.src.a
  i' : SubAppZModLeComapData S.tgt.a T.tgt.a
  comm : ∀ x, T.d.linearMapIff (i.linearMapIff x) = i'.linearMapIff (S.d.linearMapIff x)
def Ext.reflImpl (S : MetricSpaceCountablePolynomialDep K G) : Ext S S := ⟨SubAppZModLeComapData.reflImpl _, SubAppZModLeComapData.reflImpl _, fun _ => rfl⟩
def Ext.trans {S T U : MetricSpaceCountablePolynomialDep K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.finrankBound {S T : MetricSpaceCountablePolynomialDep K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.finrankBound ρ) (T.finrankBound ρ) :=
  ⟨E.i.finrankBound ρ, E.i'.finrankBound ρ, E.comm⟩
def SublatticeMemMemIsComplData (a : Action G M) : Prop :=
  ∀ u : M.F, (∀ g, a.smul g u = u) → ∃ (N : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) (u' : N.F),
    L2Filtration.IsOpposite (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) u) u' ∧ ∀ x, L2Filtration.PairingsCancelOnSteps (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) u) u' (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x)

end ArithmeticProofFramework.ResidueGeometry
