module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.Local
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.AevalIdentityCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def inlInrInl : kroneckerMapTraceEnd where
  V := MoveCarrier E
  X _ := MoveCarrier_2 ρ κ I j
  T := tendstoGtElimDistinct s I E j
  y := inlInr_8 E j L
  wt := inlInProof_12 s I E j
  finsuppStrictBound := -(L * submoduleRatFunc I j)

def adjoinIdentityCMFieldProperties (E : κ → Finset ℝ) : kroneckerMapTraceEnd :=
  adjoinIdentity L (fun _ : ρ => mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I j)) (fun i => (cMFieldProperties_3 I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem cMFieldPropertiesGt : AevalIdentityCondition_2 (inlInrInl s I E j L) (fun p : ρ × κ × UniformDyadicSample I j =>
    inlLab s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [inlInrInl, tendstoGtElimDistinct, Fintype.sum_prod_type, aevalIdentityIdentity_5]

private theorem inlLabEqMul (r i ω) :
    (inlInrInl s I E j L).supportLeUniv (inlLab s I E j r i ω) = s.β i - ioiLogUniv (s.x i) I j - L * submoduleRatFunc I j := by
  refine congrArg (· + -(L * submoduleRatFunc I j)) (Fintype.sum_eq_single (α := MoveCarrier E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def recSupIdentity (p : ρ × κ × UniformDyadicSample I j) : ∀ v, (adjoinIdentityCMFieldProperties s I j L fun _ => E).X v :=
  Sum.rec (mvPolynomialMatrix.supIdentity (fun _ : ρ => mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I j)) p.1 fun _ => p.2.2)
    (mvPolynomialMatrix.supIdentity (fun i => (cMFieldProperties_3 I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.lab (s.x p.2.1 e)))

variable {s I E j L} in
private theorem inlIdentity_75 (r i ω) : recSupIdentity s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  mvPolynomialMatrix.supIdentityIdentity_4 (a := fun _ : ρ => mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem inrIdentity_28 (r i ω) : recSupIdentity s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  mvPolynomialMatrix.supIdentityIdentity_4 (a := fun i => (cMFieldProperties_3 I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem inrEqLab (r i ω) (e : E) :
    recSupIdentity s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.lab (s.x i e)) :=
  mvPolynomialMatrix.supIdentityIdentity_4 (a := fun i => (cMFieldProperties_3 I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem inrEqNone (r ω) {i c} (h : c ≠ i) (l) :
    recSupIdentity s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  mvPolynomialMatrix.supIdentityEqNone (a := fun i => (cMFieldProperties_3 I j (s.x i) E).up (s.β i)) _ h l

private theorem aevalIdentityIdentity_87 {A : Type} {e : mvPolynomialMatrix A} {ψ} (h : FlatRecTheory.ImpCongrRightData e ψ) (ω x) : e.T ω x = aevalIdentity_3 (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [aevalIdentityEqOne hx, hx, h.one]
  · rw [aevalIdentityEqZero_3 hx, h.zero ω x hx]

private theorem recGtGt :
    AevalIdentityCondition_2 (adjoinIdentityCMFieldProperties s I j L fun _ => E) (recSupIdentity s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  adjoinIdentityGt_2 L (fun _ => aevalIdentityIdentity_87 (FlatRecTheory.ImpCongrRightData.subInProof_9 _))
    (fun i => aevalIdentityIdentity_87 ((FlatRecTheory.recGt_2 I j (s.x i) E).up (s.β i))) _

private theorem mulIdentity_728 (p) : (adjoinIdentityCMFieldProperties s I j L fun _ => E).supportLeUniv (recSupIdentity s I E j L p) =
    s.β p.2.1 - ioiLogUniv (s.x p.2.1) I j - L * submoduleRatFunc I j := by
  refine (adjoinIdentityEqInl ..).trans (congrArg (· - L * submoduleRatFunc I j) ?_)
  refine (congrArg₂ (· + ·) (mvPolynomialMatrix.supIdentityIdentity_3 _) (mvPolynomialMatrix.supIdentityIdentity_3 _)).trans ?_
  simp [mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.subInProof_9, mvPolynomialMatrix.up, cMFieldProperties_3, sub_eq_neg_add]

private theorem zXConditionGt_2 : (adjoinIdentityCMFieldProperties s I j L fun _ => E).ZXCondition (inlInrInl s I E j L) := by
  refine (recGtGt s I E j L).evalDistinct (cMFieldPropertiesGt s I E j L) ?_ fun p =>
    ((mulIdentity_728 ..).trans (inlLabEqMul ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := UniformDyadicSample.injectiveCMFieldProperties ht.2
    rfl
  have source (hl : (adjoinIdentityCMFieldProperties s I j L fun _ => E).y (.inr l) = 0) :
      recSupIdentity s I E j L (r, i, ω) (.inr l) = recSupIdentity s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := UniformDyadicSample.injectiveCMFieldProperties ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (inrEqLab ..).trans ((congrArg some he.2).trans (inrEqLab ..).symm)
    · exact (inrEqNone _ _ hc _).trans (inrEqNone _ _ hc _).symm

private theorem zXConditionGtRecGt : (inlInrInl s I E j L).ZXCondition ((adjoinIdentityCMFieldProperties s I j L fun _ => E).recGt (M := κ) (.inr none) id
    fun e : E => !₂[e * derivMemW j, 0]) := by
  refine (cMFieldPropertiesGt s I E j L).evalDistinct ((recGtGt s I E j L).recGt _ _ _) ?_ fun p =>
    ((inlLabEqMul ..).trans ((kroneckerMapTraceEnd.inlIdentity_6 ..).trans (mulIdentity_728 ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((inrIdentity_28 ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (inrIdentity_28 ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((inlIdentity_75 ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (inlIdentity_75 ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((inrEqLab ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (inrEqLab ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem singleIdentityBound_2 (hE : ∀ i, RenamingCondition_2 (s.x i) E) :
    (adjoinIdentityCMFieldProperties s I j L fun i => singleIdentity_5 (s.x i)).ex F L ≤ (inlInrInl s I E j L).ex F L :=
  ((matrixComapSubmodule (fun _ => mvPolynomialMatrix.ZXCondition.reflImpl _) (fun i => (detLogEvalDistinct (eInclusion (hE i))).up le_rfl) _).trans
    (zXConditionGt_2 s I E j L)).sumLeCard F hL

theorem singleIdentityBound (hx : ∀ i, (s.x i).IsFinitelySupportedFiltration) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * derivMemW j ≤ R) :
    (inlInrInl s I E j L).ex F L ≤ (adjoinIdentityCMFieldProperties s I j L fun i => singleIdentity_5 (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e hInrIdentity_5 singleIdentity_180 using fun i => existsLabCMFieldProperties (I := I) (hx i) (singleIdentity_16 (hx i)) hE hR
  have h₁ := kroneckerMapTraceEnd.recGtLeExp F (M := κ) (adjoinIdentityCMFieldProperties s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * derivMemW j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((FlatRecTheory.normIdentity_14 _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (FlatRecTheory.valuePos_10 j))).trans_le (hR e e.2)))) hL
  have h₂ := expBound_35 F (s := L) hL h0 (fun _ : ρ => (mvPolynomialMatrix.ZXCondition.reflImpl (mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I j))).emptyElim_4 R)
    (fun i => (hInrIdentity_5 i).up (s.β i)) (s.v.map (↑))
  have h₃ := expIdentityMulLeMulOfNonnegLeftLe F (s := L) hL (fun _ : ρ => (mvPolynomialMatrix.ZXCondition.reflImpl (mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I j))).emptyElim)
    (fun i => (singleIdentity_180 i).up (s.β i)) (s.v.map (↑))
  refine ((zXConditionGtRecGt s I E j L).sumLeCard F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem singleIdentityEqAdjoinIdentity (hF : F.IsPositivelyHomogeneous) (hx : ∀ i, (s.x i).IsFinitelySupportedFiltration) :
    (adjoinIdentityCMFieldProperties s I j L fun i => singleIdentity_5 (s.x i)).ex F L =
      (adjoinIdentity 1 (fun _ : ρ => (cMFieldProperties_2 I j PartitionPath.zero).up (-0))
        (fun i => (cMFieldProperties_2 I j (aevalIffEvalIff (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [adjoinIdentityCMFieldProperties, ← evalIffIdentity_3 F hF ht, one_div_mul_cancel hL.ne']
  simp only [TagTransposeTransposeTheory.evalIffIdentity_5]
  have cardLeMinpoly (e : mvPolynomialMatrix (UniformDyadicSample I j)) : e.up (-0) = e := by simp [mvPolynomialMatrix.up]
  rw [cardLeMinpoly]
  exact kroneckerMapTraceEnd.notNotIteTrueEq F 1
    (matrixComapSubmodule (fun _ => (mvPolynomialMatrix.evalIff_14 _).1.trans aevalIff_13.2) (fun i => (eqvEvalIff (hx i) ht.le).2.up le_rfl) _)
    (matrixComapSubmodule (fun _ => aevalIff_13.1.trans (mvPolynomialMatrix.evalIff_14 _).2) (fun i => (eqvEvalIff (hx i) ht.le).1.up le_rfl) _)

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
