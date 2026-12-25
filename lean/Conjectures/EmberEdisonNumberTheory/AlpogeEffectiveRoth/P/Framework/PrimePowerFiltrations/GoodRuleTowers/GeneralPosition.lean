module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Below
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n j j' : ℕ}

inductive GeneralPositionImpl (D : PrimeDigitModel W) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | supportMemIdeal {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {j : ℕ} (hj : j ≤ n) :
      GeneralPositionImpl D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : GeneralPositionImpl D E (entropyFiltration W E) (entropyFiltration W E)

structure FamImpl (D : PrimeDigitModel W) (γ : ℝ → ℝ≥0) (X : ∀ j, PrimePowerFiltrationRule W j) : Prop where
  coneAckMembershipNe : IsBoundedWeight p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : MixedSampleSpace → ZMod (p ^ n)⦄, IsUniformLocal E → Span (GeneralPositionImpl D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, IsUniformLocal E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : PrimeDigitModel W} [W.IsDense] {E : MixedSampleSpace → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, PrimePowerFiltrationRule W j}

omit [W.IsDense] in
theorem xIdentity_40 (x : PrimePowerFiltrationRule W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => polynomialIdentityEqX _)

theorem matrixEqMul_22 (hp : 7 ≤ p) (hE : IsUniformLocal E) (h : IsBoundedWeight p γ) (hj : j ≤ n) :
    conePairing (entropyFiltration W E) (low D n γ j E) = j * weightMass p γ := by
  have one : entropyFiltration W E = low D n 1 n E := by
    rw [← spanRangeIdentity_2 (D := D) hE]
    exact IsDenseHjTheory.spanIdentityMemRangeEq (fun i hi => by simp [lowInProof_3, hi]) E
  rw [one, matrixEqMin_2 hp hE IsDenseHjTheory.constIndicatorBase h le_rfl, min_eq_right hj]
  simp [weightInner, weightMass]

variable (D) in
theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim (hp : 7 ≤ p) (hE : IsUniformLocal E) : ∃ hyInProof_2, FlatComapBoundMemSpanData (truncEntropySum W n E) hyInProof_2 (IsDenseHjTheory.spanRange_7 D E) (GeneralPositionImpl D E) := by
  obtain ⟨hyInProof_2, topInProof, comapBound⟩ := lamEqFinrankIdentity D hE
  have mass : ∀ {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) {j : ℕ} (hj : j ≤ n),
      conePairing (entropyFiltration W E) (low D n (windowIndicator η l) j E) = conePairing (entropyFiltration W E) ((L.G j).up n E) := fun h L j hj => by
    rw [matrixEqMul_22 hp hE (indicatorBase_2 _ _) hj, ((L.good j).matrixGtIndicatorBase h hj).2.2.2.2.1 E hE, weightMass, h.indicatorBaseIdentity.1]
  refine ⟨hyInProof_2, topInProof, IsDenseHjTheory.spanRange_9 hE, comapBound, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | supportMemIdeal h hI L hj => exact lowMembership (indicatorBase_2 _ _) _
    | top => exact ⟨_, fun _ => IsDenseHjTheory.constIndicatorBase, (spanRangeIdentity_2 hE).symm⟩
  · cases hx with
    | supportMemIdeal h hI L hj => exact matrixLow_2 h L hj hE
    | top => exact IsAsymptotic.reflImpl _ _
  · cases hx with
    | supportMemIdeal h hI L hj =>
      cases hx' with
      | supportMemIdeal h' hI' L' hj' =>
        rw [matrixEqMin_4 h h' hI hI' L L' hj hj' hE, matrixEqMin_2 hp hE (indicatorBase_2 _ _) (indicatorBase_2 _ _) hj]
      | top => rw [matrixIdentity, mass h L hj, matrixIdentity]
    | top =>
      cases hx' with
      | supportMemIdeal h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace FamImpl
variable (hp : 7 ≤ p) (F : FamImpl D γ X)
include hp F
theorem isOpenMemTarget (hj : j ≤ n) (hE : IsUniformLocal E) : IsAsymptotic (truncEntropySum W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE
  G.genRefl (F.span hj hE)
theorem lowIdentity (F' : FamImpl D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((X j).up n E) ((X' j').up n E) = conePairing (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE
  G.leAntisymmComapBoundEq (F.span hj hE) (F'.span hj' hE)
theorem eNNRealLeMetric (hj : j ≤ n) (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) ((X j).up n E) = conePairing (entropyFiltration W E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE
  G.leAntisymmComapBoundEq (.gen .top) (F.span hj hE)
theorem distIdentity_11 (F' : FamImpl D γ' X') (hj : j ≤ n) (hE : IsUniformLocal E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow,
    F.lowIdentity hp F hj hj hE, F'.lowIdentity hp F' hj hj hE, F.lowIdentity hp F' hj hj hE]
end FamImpl

theorem matrixCondition_20 (hp : 7 ≤ p) (hE : IsUniformLocal E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedWeight p (δ i)) {x : W.M.F}
    (h : IsAsymptotic (truncEntropySum W n E) x (digitFiltration D n δ E)) : IsPolarToInvariants x := by
  simpa using (IsAsymptotic.zMod_3 hE (by omega) hδ h).1 0

theorem FamImpl.eqvRefl (hp : 7 ≤ p) (F : FamImpl D γ X) (hj : j ≤ n) : IsCenteredEquivariant ((X j).up n) :=
  ⟨(F.eqv j).comp (polynomialIdentityZMod hj), fun _ hE => matrixCondition_20 hp hE (lowInProof_4 F.coneAckMembershipNe j) (F.isOpenMemTarget hp hj hE)⟩

theorem famIndicatorBase {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) : FamImpl D (windowIndicator η l) L.G where
  coneAckMembershipNe := indicatorBase_2 η l
  span _ _ hj _ _ := .gen (.supportMemIdeal h hI L hj)
  eqv j := (L.good j).isCenteredEquivariant.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := submoduleZMod_61 h L i

theorem extendCondAevalIff : FamImpl D 0 fun _ _ => 0 where
  coneAckMembershipNe := IsDenseHjTheory.constMeasure
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← IsDenseHjTheory.valueEqZero_78 (D := D) hE]
      exact IsDenseHjTheory.spanIdentityMemRangeEq (fun i _ => by simp [lowInProof_3]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := valueEqZero_4 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem FamImpl.smul (F : FamImpl D γ X) (c : ℝ≥0) : FamImpl D (c • γ) fun j E => c • X j E where
  coneAckMembershipNe := F.coneAckMembershipNe.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← IsDenseHjTheory.spanRangeIdentity_10 hE (lowInProof_4 F.coneAckMembershipNe j)]
      exact IsDenseHjTheory.spanIdentityMemRangeEq (fun i _ => by simp [lowInProof_3]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem addIdentity_73 {κ : ZMod (p ^ n)} {x x' y y' : PrimePowerFiltrationRule W n} (hx : IsCenteredEquivariant x) (hx' : IsCenteredEquivariant x')
    (hxx : ∀ E, IsUniformLocal E → IsPolarToInvariants (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : IsDenseHjTheory.LeShift κ x y) (s' : IsDenseHjTheory.LeShift κ x' y') :
    IsDenseHjTheory.LeShift κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have zMod_8 : ∀ {L}, IsUniformLocal (pairVariables L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hL
    exact (distIdentity_2 ind (hx.isCentered _ h₁) (hx'.isCentered _ h₁) (hxx _ h₁) (hx.eqv.aevalEqU h₁) (hx'.eqv.aevalEqU h₁) (hy.aevalEqU h₂)
      (hy'.aevalEqU h₂)).2.2.symm
  beta_reduce
  rw [zMod_8 hE, zMod_8 (IsDenseHjTheory.addGt_4 hE κ), s E E' hE, s' E E' hE]

theorem FamImpl.box (hp : 7 ≤ p) (F : FamImpl D γ X) (F' : FamImpl D γ' X') : FamImpl D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : MixedSampleSpace → ZMod (p ^ n)⦄, IsUniformLocal E →
      Span (GeneralPositionImpl D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (spanRangeIdentity (lowInProof_4 F.coneAckMembershipNe j) (lowInProof_4 F'.coneAckMembershipNe j) 1 hE).1]
      exact IsDenseHjTheory.spanIdentityMemRangeEq (fun i _ => by by_cases hi : i < j <;> simp [lowInProof_3, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    coneAckMembershipNe := F.coneAckMembershipNe.add F'.coneAckMembershipNe
    span := span
    eqv j g E hE := by rw [isometrySmulLipschitzWithEq, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := addIdentity_73 (F.eqvRefl hp hj) (F'.eqvRefl hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE
        matrixCondition_20 hp hE (lowInProof_4 (F.coneAckMembershipNe.add F'.coneAckMembershipNe) j) (G.genRefl (span hj hE)))
      (F.eqvRefl hp hj').eqv (F'.eqvRefl hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem matrixPos (hp : 7 ≤ p) (h : IsWindowRangeWeight p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, FamImpl D γ' X ∧ hasSumGtSum p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := indicatorBaseGe hp h hε
  obtain ⟨X, F⟩ : ∃ X, FamImpl D (∑ i, c i • windowIndicator (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, FamImpl D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, extendCondAevalIff⟩ fun i _ => ?_
    obtain ⟨L⟩ := strictMonoEqUniv (D := D) (par i).1
    exact ⟨_, (famIndicatorBase (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
