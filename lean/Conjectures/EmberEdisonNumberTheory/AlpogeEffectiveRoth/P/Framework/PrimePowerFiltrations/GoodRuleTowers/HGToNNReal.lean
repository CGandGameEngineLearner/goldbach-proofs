module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.MatrixConditionEqLab

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

def normLeBoundedContinuousFunction {n : ℕ} (x y : PrimePowerFiltrationRule W n) (α : ℝ≥0) : PrimePowerFiltrationRule W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev PrimePowerFiltrationRule.mul {n : ℕ} (c : ℝ≥0) (x : PrimePowerFiltrationRule W n) : PrimePowerFiltrationRule W n := fun E => c • x E

structure SubReadSurjReadData (D : PrimeDigitModel W) (n : ℕ) (η l : ℝ) where
  G : ℕ → PrimePowerFiltrationRule W n
  f : ℕ → PrimePowerFiltrationRule W n
  q : ℕ → PrimePowerFiltrationRule W n
  valueEqZero_21 : ∀ E, G 0 E = 0
  eqvReflSubmoduleMatrix : ∀ j ≤ n, IsCenteredEquivariant (G j)
  zMod_24 : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  mulIdentity_30 : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsUniformLocal E → G j (fun ω => β * E ω) = G j E
  diffHj : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  lamGt_2 : ∀ j ≤ n, Le (G j) (entropyFiltration W)
  matrixEqMul_2 : ∀ j ≤ n, ∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (G j E) = j * windowMass η ∧ radius (G j E) ^ 2 = j * windowMass η
  matrixGt_6 : ∀ j ≤ n, ∀ E, IsUniformLocal E →
    IsAsymptotic (truncEntropySum W n E) (G j E) (digitFiltration D n (fun i => if i < j then windowIndicator η l else 0) E)
  hLtInProof_4 : ∀ j < n, ∀ L L', IsUniformLocal (pairVariables L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  eqvReflInd : ∀ j < n, IsCenteredEquivariant (f j)
  eqvReflEqv : ∀ j < n, Le (f j) (entropyFiltration W)
  hPowEqLog : ∀ j < n, ∀ E, IsUniformLocal E → radius (f j E) ^ 2 = Real.log p + j * windowMass η
  zMod_85 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  eqvReflEqv_2 : ∀ j < n, Le (f j) (f j)
  addIdentity_44 : ∀ j < n, ∀ L L', IsUniformLocal (pairVariables L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  hLtInProof_7 : ∀ j < n, Le (G (j + 1)) (f j)
  hLtInProof_2 : ∀ j < n, IsCenteredEquivariant (q j)
  zMod_116 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  isUnitIdeal_2 : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsUniformLocal E → q j (fun ω => β * E ω) = q j E
  hLtInProof_6 : ∀ j < n, Le (q j) (q j)
  diagonalLePow : ∀ j < n, Le (q j) fun E => hiEndNNReal η l • entropyFiltration W E
  hLamBound : ∀ j < n, ∀ E, IsUniformLocal E → radius (q j E) ≤ 2 * l * √(n + 1)
  hLtInProof_3 : ∀ j < n, ∀ L L', IsUniformLocal (pairVariables L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ hiEndNNReal η l • G j L' = q j L ⊞₂ hiEndNNReal η l • G j L'
  zModGt_2 : ∀ j < n, ∀ α ≤ 1, IsCenteredEquivariant (normLeBoundedContinuousFunction (G j) (G (j + 1)) α) ∧ Le (normLeBoundedContinuousFunction (G j) (G (j + 1)) α) (entropyFiltration W) ∧
    Le (G j) (normLeBoundedContinuousFunction (G j) (G (j + 1)) α)
  matrixEqAdd_6 : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, IsUniformLocal E →
    conePairing (normLeBoundedContinuousFunction (G j) (G (j + 1)) α E) (normLeBoundedContinuousFunction (G j) (G (j + 1)) α' E) = (j + α * α') * windowMass η
  addIdentity_101 : ∀ j < n, ∀ α ≤ 1, ∀ L L', IsUniformLocal (pairVariables L L') →
    normLeBoundedContinuousFunction (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = normLeBoundedContinuousFunction (G j) (G (j + 1)) α L ⊞₂ G j L'
  spanGtIndicatorIdentity : ∀ j < n, ∀ α ≤ 1, ∀ E E', IsUniformLocal (pairVariables E E') → IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G j) (G (j + 1)) α E) ∧ IntegrableDoubleFactorialCondition (q j E) ∧
    IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ IntegrableDoubleFactorialCondition (q j E ⊞₂ hiEndNNReal η l • G j E')
  labToNNReal : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
    let X := lab (PrimePowerFiltrationRule.mul l.toNNReal x) (PrimePowerFiltrationRule.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pairVariables E₁ E₂) Z → (∀ v ∈ C, IsFixedByStabilizer Z (y v)) →
      fibZMod p C (fun v => X v ⊞₂ y v) s = fibZMod p C X s ⊞₂ fibZMod p C y s) ∧
    IsPolarToInvariants (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) ∧
    aevalEqRange W (aevalIdentity_4 η l) (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) = lab (q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G j)) E₁ E₂ (6 : ZMod p)
  toNNRealLePow : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → IsCenteredEquivariant (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q j))) ∧ ∀ E, IsUniformLocal E →
    dist (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  submoduleZMod_38 : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (pairVariables E E') →
    projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  zeroGe : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsUniformLocal (pairVariables E₁ E₂) →
    2 * Real.exp (windowMass η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (normLeBoundedContinuousFunction (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s)
      (lab (normLeBoundedContinuousFunction (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (normLeBoundedContinuousFunction (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowMass η) / C.card
  labDist : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsUniformLocal (pairVariables E₁ E₂) → 3 ≤ C.card →
    let Φ := lab (q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G j)) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η)

open PrimeCharPCondition_3 in
private theorem GoodRuleTower.xLePow_3 [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) (T : GoodRuleTower D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact PrimeCharPCondition_3.xLePow_3 hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := PrimeCharPCondition_3.xLePow_3 hn ((O.liftInProof_2 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [addIdentity_22 i.le_succ hn] at step
    exact Le.trans (eqvTop (hi.trans hi') (T.good j).isCenteredEquivariant).eqv (eqvTop hi' (T.good i).isCenteredEquivariant)
      (eqvTop hn (T.good (i + 1)).isCenteredEquivariant).eqv (ih hi') step
namespace PrimeCharPCondition_3
variable {j n : ℕ}
private theorem tagEqEq (x y : PrimePowerFiltrationRule W j) (α : ℝ≥0) : normLeBoundedContinuousFunction (x.up n) (y.up n) α = (normLeBoundedContinuousFunction x y α).up n := rfl
private theorem tagEq (c : ℝ≥0) (x : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule.mul c (x.up n) = (PrimePowerFiltrationRule.mul c x).up n := rfl

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  (hj : j + 1 ≤ n) {G' q x : PrimePowerFiltrationRule W (j + 1)} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
include h hG hj
private theorem valueEqExp {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← addIdentity_22 j.le_succ hj G]
  exact addIdentity_77 (y := PrimePowerFiltrationRule.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem leSuccHG {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    IntegrableDoubleFactorialCondition (x.up n E₁) ∧ IntegrableDoubleFactorialCondition (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← addIdentity_22 j.le_succ hj G]
  exact hx.spanGtIndicatorIdentity h hG (O.liftGtAdd h hG ϱ) (polynomialIdentity_8 hj hj hE)
private theorem liftIdentity_15 (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowIndicator η l) x ∧ normLeBoundedContinuousFunction (G.up n) (G'.up n) α = x.up n :=
  ⟨_, liftGtAdd_2 h hG hG' hα, by rw [← addIdentity_22 j.le_succ hj G, tagEqEq]; rfl⟩

variable (hG' : O.Lift 1 (windowIndicator η l) G') (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q)
section hGInProof_12
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem zModGt_2 : IsCenteredEquivariant (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) ∧ Le (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) (entropyFiltration W) ∧
    Le (G.up n) (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := liftIdentity_15 h hG hj hG' hα
  rw [e, ← addIdentity_22 j.le_succ hj G]
  exact ⟨eqvTop hj hx.isCenteredEquivariant, oneSmulEqv hj hx.isCenteredEquivariant.eqv (by simpa only [one_smul] using hx.le),
    xLePow_3 hj ((O.liftInProof_2 h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem matrixEqAdd_6 (hα' : α' ≤ 1) (hE : IsUniformLocal E₁) :
    conePairing (normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁) (normLeBoundedContinuousFunction (G.up n) (G'.up n) α' E₁) = (j + α * α') * windowMass η := by
  rw [← addIdentity_22 j.le_succ hj G]
  exact matrixEqAdd h hG hG' hα hα' (polynomialIdentity_4 hj hE)
private theorem addIdentity_101 (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    normLeBoundedContinuousFunction (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := liftIdentity_15 h hG hj hG' hα
  simpa only [one_smul, e] using valueEqExp h hG hj hx hE
include hq in
private theorem spanGtIndicatorIdentity (hE : IsUniformLocal (pairVariables E₁ E₂)) : IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁) ∧ IntegrableDoubleFactorialCondition (q.up n E₁) ∧
    IntegrableDoubleFactorialCondition (normLeBoundedContinuousFunction (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ IntegrableDoubleFactorialCondition (q.up n E₁ ⊞₂ hiEndNNReal η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := liftIdentity_15 h hG hj hG' hα
  have sub := leSuccHG h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (leSuccHG h hG hj hq hE).1, sub.2, (leSuccHG h hG hj hq hE).2⟩
private theorem zeroGe (C : Finset (OnePoint (ZMod p))) (s) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hC : 2 * Real.exp (windowMass η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (normLeBoundedContinuousFunction (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s) (lab (normLeBoundedContinuousFunction (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (normLeBoundedContinuousFunction (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * windowMass η) / C.card := by
  rw [← addIdentity_22 j.le_succ hj G, tagEqEq, tagEqEq, tagEqEq, labIdentity_4 hj, labIdentity_4 hj]
  exact hG'.toNNRealLabGe h hG (polynomialIdentity_8 hj hj hE) C hα hC s
end hGInProof_12

include hq
include hG' in
private theorem labToNNReal {x : PrimePowerFiltrationRule W n} (hx : x = (lowDigitExtension G).up n ∨ x = G'.up n) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    let X := lab (PrimePowerFiltrationRule.mul l.toNNReal x) (PrimePowerFiltrationRule.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pairVariables E₁ E₂) Z → (∀ v ∈ C, IsFixedByStabilizer Z (y v)) →
      fibZMod p C (fun v => X v ⊞₂ y v) s = fibZMod p C X s ⊞₂ fibZMod p C y s) ∧
    IsPolarToInvariants (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) ∧ aevalEqRange W (aevalIdentity_4 η l) (fibZMod p (onePointZMod_5 p) X (6 : ZMod p)) =
      lab (q.up n) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : PrimePowerFiltrationRule W (j + 1), x = x'.up n ∧ (x' = lowDigitExtension G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := measurableSetGtToNNReal h hG hG' hx'
  have u := polynomialIdentity_8 hj hj hE
  have low : IsDeterminedBy (pairVariables (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂)) (pairVariables E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (lowDigits p (j + 1) a.1, lowDigits p (j + 1) a.2)) e
  rw [← addIdentity_22 j.le_succ hj G, tagEq _ x', tagEq l.toNNReal (G.up _), tagEq (hiEndNNReal η l), labIdentity_4 hj, labIdentity_4 hj]
  exact ⟨fun Z y C s hZImpl hy => lift.labIdentity h hG u C (hZImpl.mono low fun _ _ e => e) y hy s, matrixConditionEqLab h hG hq hS hA lift u⟩
private theorem toNNRealLePow {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (isOpenMemTarget : ∀ L, IsUniformLocal L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    IsCenteredEquivariant (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q.up n))) ∧ ∀ E, IsUniformLocal E →
      dist (shiftProj W l.toNNReal (PrimePowerFiltrationRule.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (PrimePowerFiltrationRule.mul ρ q) := hq.isCenteredEquivariant.eqv.smul ρ
  rw [tagEq]
  refine ⟨⟨eqvInProof_6 (eqv.comp (polynomialIdentityZMod hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [polynomialIdentityIdentity_10 hj eqv _ hE]
  exacts [(O.liftGt h hG hq hρ).isCenteredEquivariant.isCentered _ (polynomialIdentity_4 hj hE), isOpenMemTarget _ (polynomialIdentity_4 hj hE)]
private theorem labDist (C : Finset (OnePoint (ZMod p))) (s) (hE : IsUniformLocal (pairVariables E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := lab (q.up n) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (G.up n)) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η) := by
  rw [← addIdentity_22 j.le_succ hj G, tagEq, labIdentity_4 hj]
  exact hq.labDist_2 h hG (polynomialIdentity_8 hj hj hE) C hC s
end PrimeCharPCondition_3

end ArithmeticProofFramework.ResidueGeometry
