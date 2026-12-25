module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
open RadialMetricAction DependsOnIndATheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

def OnePointCondition (x y : PrimePowerFiltrationRule W n) : Prop :=
  ∀ L L', IsUniformLocal (pairVariables L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem shiftZMod {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) : IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) := by
  obtain ⟨u₁, lamSubmodule, ind⟩ := indepIff.1 hE
  obtain ⟨v, algebraicIndependentNeZero⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact indepIff.2 ⟨v, lamSubmodule, algebraicIndependentNeZero⟩

variable {x y z : PrimePowerFiltrationRule W n}
theorem OnePointCondition.smul (h : OnePointCondition x y) (c : ℝ≥0) : OnePointCondition (PrimePowerFiltrationRule.mul c x) (PrimePowerFiltrationRule.mul c y) := fun L L' hL => by
  rw [← boxIdentity, ← boxIdentity, h L L' hL]

theorem OnePointCondition.stepShiftZModEq (h : OnePointCondition x y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂ = x (isHomogeneousMemAlgebraMap E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (isHomogeneousMemAlgebraMap E₁ E₂ (t + p)) ⊞₂ y E₂ = x (isHomogeneousMemAlgebraMap E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (shiftZMod hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [isHomogeneousMemAlgebraMap]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev existsIdealMvPolynomial (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem OnePointCondition.labIdentity_2 (h : OnePointCondition x y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) :
    lab x y E₁ E₂ (existsIdealMvPolynomial p s) = x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂ := by
  have line : onePointZMod E₁ E₂ (existsIdealMvPolynomial p s) = isHomogeneousMemAlgebraMap E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [isHomogeneousMemAlgebraMap, onePointZMod, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.stepShiftZModEq hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem OnePointCondition.trans [W.IsDense] (h : OnePointCondition x y) (hx : Eqv x) (hy : IsCenteredEquivariant y) (hz : Eqv z) (h' : Le y z) :
    OnePointCondition x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := indepIff.1 hL
  have subringInProof_8 := fun A : MixedSampleSpace → ZMod (p ^ n) => (hz.aevalEqU u').mono (submoduleInjective_2 A L')
  have hIndepIdentity_93 : ∀ {A D}, LeadInlCarrier A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.isCentered D t.indAInProof_2
    have xEqZero := hy.eqv.aevalEqU t.indAInProof_2
    rw [(distIdentity_3 t.indepInProof_8 n xEqZero ((hx.aevalEqU t.indAInProof).mono (submoduleInjective A L')) (subringInProof_8 A)).2,
      (distIdentity_3 t'.indepInProof_8 n xEqZero ((hx.aevalEqU t'.indAInProof).mono (submoduleInjective _ L')) (subringInProof_8 _)).2, boxMidIdentityEq (y D),
      boxMidIdentityEq (y D), h A D t.valuationIdentity_2]
  have move₂ : ∀ {A D}, LeadInlCarrier A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.aevalEqU t.indAInProof).mono (submoduleInjective A L')
    rw [boxMidIdentityEq (x A), (distIdentity_3 t.indepInProof_8 (hy.isCentered D t.indAInProof_2) (hy.eqv.aevalEqU t.indAInProof_2) (subringInProof_8 A) fx).2,
      (distIdentity_3 t'.indepInProof_8 (hy.isCentered _ t'.indAInProof_2) (hy.eqv.aevalEqU t'.indAInProof_2) (subringInProof_8 A) fx).2,
      h' D L' (indepIff.2 ⟨t.indAInProof_2, u', t.valueEqZero_69⟩)]
  obtain ⟨D, t⟩ := qEqZero u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← hIndepIdentity_93 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, hIndepIdentity_93 (t.right fun c => c), move₂ t]
  have f₁ : IsFixedByStabilizer (pairVariables L L') (x fun ω => L ω + p * L' ω) :=
    (hx.aevalEqU t₁.indAInProof).mono (dependsOnGt (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (pairVariables L L'))
  rw [← dist_eq_zero, ← (distIdentity_3 t.indepInProof_8 (hy.isCentered D t.indAInProof_2) (hy.eqv.aevalEqU t.indAInProof_2)
    ((submoduleMatrixIsClosed _).1.box _ f₁ _ (subringInProof_8 L)) ((submoduleMatrixIsClosed _).1.box _ ((hx.aevalEqU u).mono (submoduleInjective L L')) _ (subringInProof_8 L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def rangeBound (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => existsIdealMvPolynomial p (c i)

theorem injectiveGtOnePoint (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => existsIdealMvPolynomial p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem onePointIdentity (hc : Function.Injective fun i => (c i : ZMod p)) : (rangeBound p c).card = k := by
  classical
  rw [rangeBound, Finset.card_image_of_injective _ (injectiveGtOnePoint hc), Finset.card_univ, Fintype.card_fin]

theorem subfieldOnePoint (s : ℤ) : onePointEmbedding (K := PrimeFieldClosure p) p (existsIdealMvPolynomial p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (PrimeFieldClosure p)) s)

theorem univIdentity_3 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (existsIdealMvPolynomial p (c i)) = z i) (s : ℤ) : hZImpl p c z s = fibZMod p (rangeBound p c) w (existsIdealMvPolynomial p s) := by
  classical
  have image : (rangeBound p c).map (onePointEmbedding (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun i => ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    ext v
    simp [rangeBound, subfieldOnePoint]
  rw [hZImpl, fibZMod, subfieldOnePoint]
  refine (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_).trans (congrArg (frobeniusLimit p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = v := by simpa using hvImpl
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← subfieldOnePoint, Function.leftInverse_invFun (onePointEmbedding p).injective]

theorem injectiveGtZMod_3 (hp : 7 ≤ p) : Function.Injective fun v => (((toNNRealSubmodule v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, toNNRealSubmodule v < p := fun v => by fin_cases v <;> simp [toNNRealSubmodule] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [toNNRealSubmodule]

theorem rangeBoundIdentity : rangeBound p (fun v => (toNNRealSubmodule v : ℤ)) = onePointZMod_5 p := by
  ext v
  simp [rangeBound, onePointZMod_5, toNNRealSubmodule, Fin.exists_fin_succ, existsIdealMvPolynomial]

end ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
