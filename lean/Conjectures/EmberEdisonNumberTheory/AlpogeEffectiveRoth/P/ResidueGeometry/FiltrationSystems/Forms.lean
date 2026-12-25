module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.GramEqDet
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.Shift

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry

theorem Cone.coneGen {L : Type} [CompleteRankLattice L] (gen : Set (L2Filtration L)) : SmulBoxSpanDisjointUnionRightData {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.zModIff {L : Type} [CompleteRankLattice L] {gen 𝒦 : Set (L2Filtration L)} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (sub : gen ⊆ 𝒦) {y : L2Filtration L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : stableGLModPow p m} {d : ℕ}

def SignIdentityWittVectorCondition (g : stableGLModPow p m) (d : ℕ) : Prop := signIdentity g d = signIdentity 1 d ∧ (wittVector_3 g fun _ : Fin d => m + 1) = low p m d

theorem atTopInProof_13 (g : stableGLModPow p m) : ∀ᶠ d in atTop, SignIdentityWittVectorCondition g d := (lowIdentity_7 g).mono fun _ h => h.2

theorem SignIdentityWittVectorCondition.finrankLeMinpoly_2 (mulEqCard : SignIdentityWittVectorCondition g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j ≤ low p m d :=
  mulEqCard.2 ▸ (powDvdPowZModLe _ hj).trans (le_iSup (fun l : Fin d => isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem SignIdentityWittVectorCondition.signIdentityMembership (mulEqCard : SignIdentityWittVectorCondition g d) {l : ℕ} (hl : d ≤ l) : basisVec l ∈ signIdentity g d :=
  mulEqCard.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace PrimePowerFiltrationSystem

def matrixNeZero (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (isHomogeneousIdentity ι (ResidueGeometry.column g l))} x}

def formsImpl (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.matrixNeZero γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.spanRange_6 γ lam ι m d}

variable [W.IsDense] (ok : SubringLamCondition p γ lam)
include ok

theorem wittVectorMembership_5 {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.wittVector_4 γ ι (wittVector_3 g j) ∈ S.matrixNeZero γ ι g d := by
  rw [S.wittVectorIdentity_6 ok.pf hj]
  exact (Cone.coneGen _).spanInProof fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem flatMem_2 : SmulBoxMatrixInfixlData (S.matrixNeZero γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 (matrixZModZModGt (ι := ι) g d)
  refine flat.elimCone (Cone.coneGen _) fun x hx => Cone.zModIff flat.coneGen ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem xIdentity_102 {z : W.M.F} (hz : z ∈ S.matrixNeZero γ ι g d) : SubMatrixLowRelEqCases z := by
  obtain ⟨a, rfl⟩ := S.xIdentity_46 ok.pf (matrixZModZModGt (ι := ι) g d) hz
  exact S.spanGeDigits ok.pf (matrixZModZModGt g d) a

theorem lowLam (mulEqCard : SignIdentityWittVectorCondition g d) {z : W.M.F} (hz : z ∈ S.matrixNeZero γ ι g d) :
    L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) z := by
  have o := (S.wittVectorLow_2 (ι := ι) ok m d).1
  refine Cone.zModIff (𝒦 := {z | L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) z})
    ⟨o.iffStepAddComm.2 (evalIff_2 _ _), fun c _ hx => o.smulStep hx c, fun _ hx _ hy => o.stepInProof hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.wittVectorEqAdd ok.pf (finrankIdentity_4 g l) hj]
  exact S.wittVectorLow_3 ok (mulEqCard.finrankLeMinpoly_2 l hj)

theorem formsLam (mulEqCard : SignIdentityWittVectorCondition g d) : SmulBoxMatrixInfixlData (S.formsImpl γ lam ι g d) :=
  have o := (S.wittVectorLow_2 (ι := ι) ok m d).1.symm
  (S.flatMem_2 ok).shift o fun _ hz => o.iffStepAddComm.1 (S.lowLam ok mulEqCard hz).symm

theorem topLow (mulEqCard : SignIdentityWittVectorCondition g d) {y : W.M.F} (hy : y ∈ S.formsImpl γ lam ι g d) : SubMatrixLowRelEqCases y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.wittVector_4 γ ι (low p m d) ∈ S.matrixNeZero γ ι g d := mulEqCard.2 ▸ S.wittVectorMembership_5 ok fun _ => le_rfl
  exact commConstSmul (S.wittVectorLow_2 ok m d).1 (S.lowLam ok mulEqCard hz)
    (fun a c => S.xIdentity_102 (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem lamMemForms {N : subringInProof_5 p m} (h : ArithmeticCondition g N) : ∀ᶠ d in atTop, S.wittVectorLow γ lam ι N ∈ S.formsImpl γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [atTopInProof_13 g, eventually_ge_atTop d₀] with d mulEqCard hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.wittVectorMembership_5 ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.lamEqWittVector (submoduleFgISup g j), ← transLeLt hd, RadialMetricAction.valueEqZero_3, boxEqTop]
  · refine ⟨_, S.wittVectorMembership_5 ok (bound _ le_rfl), 1, ?_⟩
    rw [addIdentity_208 hd, S.lamEqWittVector_2 ok fun l hl => Submodule.mem_sup_right (mulEqCard.signIdentityMembership hl), ← mulEqCard.2,
      addIdentity_229 (bound _ le_rfl), one_smul]

theorem yMemForms {y : W.M.F} (h : Cone (S.wittVectorLow γ lam ι '' {N | ArithmeticCondition g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.formsImpl γ lam ι g d := by
  have flat := (atTopInProof_13 g).mono fun d mulEqCard => S.formsLam (ι := ι) ok mulEqCard
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.lamMemForms ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
