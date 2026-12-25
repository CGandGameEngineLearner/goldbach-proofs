import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.MatrixConditionEqLab
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.AlgebIdentity

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_49
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}

omit [W.IsDense] in
theorem succHG (L : GoodRuleTower D η l) (j : ℕ) : Le (L.G j) (entropyFiltration W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem liftLeCard (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    IsCenteredEquivariant (shiftProj W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (shiftProj W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.liftGt h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := PrimeCharPCondition_3.measurableSetGtToNNReal h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.isCenteredEquivariant, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ window η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : windowTent η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem labIdentity_2 {j : ℕ} (x y : PrimePowerFiltrationRule W (j + 1)) (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    lab x y A₁ A₂ (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s) = x (isHomogeneousMemAlgebraMap A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [lab, SrcSubMembershipConstSrcData.existsIdealMvPolynomial, Int.cast_natCast]
  have hl : isHomogeneousMemAlgebraMap A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [isHomogeneousMemAlgebraMap]
  simp only [onePointZMod, onePointZMod_2, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem logBound_7 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def onePointInfinite (L : GoodRuleTower D η l) (j : ℕ) (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • lowDigitExtension (L.G j) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (toNNRealSubmodule_3 η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1)))
    (Z : MixedSampleSpace → Δ) (c : Fin 3 → W.M.F) (hE : IsUniformLocal (pairVariables A₁ A₂)) (hi : Indep (pairVariables A₁ A₂) Z) (hc : ∀ v, IsFixedByStabilizer Z (c v)) :
    dist (isDenseSubmodule (toNNRealSubmodule_3 η l) fun v => onePointInfinite L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂) ⊞₂ isDenseSubmodule (toNNRealSubmodule_3 η l) c) ^ 2 ≤
        20 * l * t * radius (polynomialIff (isDenseSubmodule (toNNRealSubmodule_3 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.two_le_l]
  obtain ⟨S, hS, hA, hx⟩ := PrimeCharPCondition_3.measurableSetGtToNNReal h hG hG' (x := lowDigitExtension (L.G j)) (Or.inl rfl)
  obtain ⟨topInProof_2, hTopInProof_52⟩ := PrimeCharPCondition_3.matrixConditionEqLab h hG hq hS hA hx hE
  set x := onePointInfinite L j A₁ A₂ with hxdef
  set X := lab (fun E => l.toNNReal • lowDigitExtension (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, toNNRealSubmodule v < p := fun v => by fin_cases v <;> simp [toNNRealSubmodule] <;> omega
  have hHGInProof : ∀ v : Fin 3, X (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) = x v := fun v => by
    exact labIdentity_2 (fun E => l.toNNReal • lowDigitExtension (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) c fun _ => 0
  have ext : ∀ v, c' (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) = c v :=
    (SrcSubMembershipConstSrcData.injectiveGtOnePoint (SrcSubMembershipConstSrcData.injectiveGtZMod_3 hp)).extend_apply c _
  have powEqDet : SrcSubMembershipConstSrcData.existsIdealMvPolynomial p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [SrcSubMembershipConstSrcData.existsIdealMvPolynomial]
  have hx₁ : hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6 = fibZMod p (onePointZMod_5 p) X (6 : ZMod p) := by
    rw [SrcSubMembershipConstSrcData.univIdentity_3 hHGInProof, SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
  have hc₁ : hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6 = fibZMod p (onePointZMod_5 p) c' (6 : ZMod p) := by
    rw [SrcSubMembershipConstSrcData.univIdentity_3 ext, SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
  have hy : ∀ v ∈ onePointZMod_5 p, IsFixedByStabilizer Z (c' v) := fun v hvImpl => by
    rw [← SrcSubMembershipConstSrcData.rangeBoundIdentity] at hvImpl
    obtain ⟨i, rfl⟩ : ∃ i, SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule i) = v := by simpa [SrcSubMembershipConstSrcData.rangeBound] using hvImpl
    exact (ext i).symm ▸ hc i
  have box := hx.labIdentity h hG hE (onePointZMod_5 p) hi c' hy (6 : ZMod p)
  have hsum : hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6 ⊞₂ hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, SrcSubMembershipConstSrcData.univIdentity_3 (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [hHGInProof, ext]),
      SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
  set u₁ := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6
  set lamSubmodule := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6
  have hIndepIffIdentity_4 := (indepIff.1 hE).2.1
  have subgroupInProof_16 : IsFixedByStabilizer A₂ ((L.G j).up (j + 1) A₂) := (O.liftInProof_2 h hG).isCenteredEquivariant.eqv.aevalEqU hIndepIffIdentity_4
  have fx : ∀ v, IsFixedByStabilizer (pairVariables A₁ A₂) (x v) := fun v => ShareDistSmulTheory.submoduleMatrixGt
    (ShareDistSmulTheory.submoduleMatrix_7 (((O.liftInProof_5 h hG).isCenteredEquivariant.eqv.aevalEqU (indepIff.1 (shiftZMod hE _)).1).mono
      (shiftZMod_2 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (ShareDistSmulTheory.submoduleMatrix_7 (subgroupInProof_16.mono fun _ _ e => congrArg Prod.snd e) _)
  have hAddIdentity_51 : aevalEqRange W (toNNRealSubmodule_3 η l) u₁ = L.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine hTopInProof_52.trans ?_
    have e := labIdentity_2 (L.q j) (fun E => hiEndNNReal η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← powEqDet]
    exact e
  obtain ⟨affineInProof, -, iL⟩ := indepIff.1 (shiftZMod hE 6)
  have hTopIdentity_20 : IsPolarToInvariants u₁ := by rw [hx₁]; exact topInProof_2
  have hMatrixConditionEqBy_3 : IsPolarToInvariants (aevalEqRange W (toNNRealSubmodule_3 η l) u₁) := by
    rw [hAddIdentity_51]
    exact (polynomialIffMatrixCondition iL (hq.isCenteredEquivariant.isCentered _ affineInProof) (hq.isCenteredEquivariant.eqv.aevalEqU affineInProof) (ShareDistSmulTheory.submoduleMatrix_7 subgroupInProof_16 _)).2
      (((O.liftInProof_2 h hG).isCenteredEquivariant.isCentered _ hIndepIffIdentity_4).smul _)
  have key := distLeLamSubmodule hE hi (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) fx 6) (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hc 6) (toNNRealSubmodule_3 η l) hTopIdentity_20 hMatrixConditionEqBy_3
  rw [hAddIdentity_51] at key
  have differentiableOnEqExp := logBound_7 (by omega) hj hn
  have hLamEqLamSubmodule : ∀ {y : PrimePowerFiltrationRule W (j + 1)}, IsCenteredEquivariant y → Le y (entropyFiltration W) → ∀ E, IsUniformLocal E → radius (y E) ≤ t := fun hy hle E hEImpl =>
    (logBound_37 hy hle hEImpl).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt differentiableOnEqExp).trans (Real.sqrt_sq ht).le)
  have casesZero : ∀ v, radius (x v) ≤ 2 * l * t := fun v => by
    refine (ShareDistSmulTheory.spanLeCard _ _).trans ?_
    rw [valuationIdentity_3, valuationIdentity_3, Real.coe_toNNReal _ hl]
    have a := hLamEqLamSubmodule (O.liftInProof_5 h hG).isCenteredEquivariant (by simpa using (O.liftInProof_5 h hG).le) _ (indepIff.1 (shiftZMod hE (toNNRealSubmodule v))).1
    have b := hLamEqLamSubmodule (O.liftInProof_2 h hG).isCenteredEquivariant (by simpa using (O.liftInProof_2 h hG).le) _ hIndepIffIdentity_4
    nlinarith
  have hu₁ : radius u₁ ≤ 6 * l * t := (sumBound_9 p (injectiveGtAlgebraicClosure hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [casesZero 0, casesZero 1, casesZero 2])
  have hH : √(H (pairVariables A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hEmbeddingEqNormEmbeddingLeHouse_2 : (toNNRealSubmodule_3 η l : ℝ) * √(H (pairVariables A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (aevalEqRange W (toNNRealSubmodule_3 η l) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg _))
  nlinarith [mul_nonneg hl ht]

end PrimeNeZeroCondition_49
theorem toNNRealToNNRealCoe : PrimeNeZeroCondition_49 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, hHGInProof_2⟩ := PrimeNeZeroCondition_49.liftLeCard h L j hρ
  rw [hl] at nm hHGInProof_2
  refine ⟨⟨⟨(O.liftInProof_5 h hG).isCenteredEquivariant, hG.isCenteredEquivariant, hq.isCenteredEquivariant⟩, ⟨by simpa using (O.liftInProof_5 h hG).le, PrimeNeZeroCondition_49.succHG L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, hHGInProof_2⟩
  have e := PrimeNeZeroCondition_49.split h L hN.idealLeOne hj hN.existsNeZeroInjective.1 (by linarith [hN.existsNeZeroInjective.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [PrimeNeZeroCondition_49.onePointInfinite, hl] using e

end Arithmetic.E.DenseGeometryEstimates
