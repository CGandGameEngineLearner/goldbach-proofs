module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.InfLeOfRightLeInfLeOfLeftLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

def PrimesENNRealCondition (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace PrimesENNRealCondition
variable {f g : Nat.Primes → ℝ≥0∞}

theorem aevalIff : PrimesENNRealCondition fun _ => 0 := by simp [PrimesENNRealCondition]
theorem mono (hg : PrimesENNRealCondition g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : PrimesENNRealCondition f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : PrimesENNRealCondition f) (hg : PrimesENNRealCondition g) : PrimesENNRealCondition fun ℓ => f ℓ + g ℓ := by
  simp only [PrimesENNRealCondition, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem comapAtTop (hf : PrimesENNRealCondition f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem summableGtLog_4 (hf : PrimesENNRealCondition f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem summableGtToReal (hf : PrimesENNRealCondition f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summableGtLog_4.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end PrimesENNRealCondition

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry}

private theorem matrixEqRel_2 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.localImageDefectENNReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (directSumSubspace S S') =
      (A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S') := by
  have : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [intMatrixCast]
  rw [localImageDefectENNReal, this, A.realize_directSum, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.directSumSubmodulesIdentity]
  simp only [SubmoduleSystem.Sub.matrixEqS]

variable (A) in
abbrev InrInlCondition_3 := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toSubmoduleSystem.Sub Unit

instance : IsModularLattice A.InrInlCondition_3 where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def cutOutInWeightGt (S : A.M.Sub Unit) : A.InrInlCondition_3 := (S, fun ℓ => A.realize ℓ S)

namespace InrInlCondition_3
def adjoinEqTop (a : A.InrInlCondition_3) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.realize ℓ a.1) (a.2 ℓ)

structure ValuationCondition (a : A.InrInlCondition_3) : Prop where
  word : A.IsStepGenerated a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.realize ℓ a.1
  fin : PrimesENNRealCondition a.adjoinEqTop

variable {a b : A.InrInlCondition_3}

theorem valueEqZero_598 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutOutInWeightGt S).adjoinEqTop ℓ = 0 := (A.pl ℓ).T.rel_eq_zero_of_le le_rfl

theorem valuationCondition_12 {S : A.M.Sub Unit} (h : A.IsStepGenerated S) : (cutOutInWeightGt S).ValuationCondition :=
  ⟨h, fun _ => le_rfl, PrimesENNRealCondition.aevalIff.mono fun ℓ => (valueEqZero_598 S ℓ).le⟩

theorem addEqRel_2 (ha : a.ValuationCondition) (hb : b.ValuationCondition) (ℓ : Nat.Primes) :
    (a ⊔ b).adjoinEqTop ℓ + (a ⊓ b).adjoinEqTop ℓ =
      a.adjoinEqTop ℓ + b.adjoinEqTop ℓ + (A.pl ℓ).T.rel (A.realize ℓ (a.1 ⊔ b.1)) (A.realize ℓ a.1 ⊔ A.realize ℓ b.1) := by
  have hle : A.realize ℓ a.1 ⊔ A.realize ℓ b.1 ≤ A.realize ℓ (a.1 ⊔ b.1) := (A.realize ℓ).mono.le_map_sup _ _
  simp only [adjoinEqTop, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [comapMatrixEq, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.relIdentity_5 (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : ArakelovDegree A)
include d

theorem relGt_7 (ha : a.ValuationCondition) (hb : b.ValuationCondition) :
    PrimesENNRealCondition fun ℓ => (A.pl ℓ).T.rel (A.realize ℓ (a.1 ⊔ b.1)) (A.realize ℓ a.1 ⊔ A.realize ℓ b.1) := by
  simp only [← matrixEqRel_2]
  exact d.summable _ _ (submoduleSystemDirectSumSubmodules ha.word hb.word)

theorem ValuationCondition.submoduleEqTop (ha : a.ValuationCondition) (hb : b.ValuationCondition) : (a ⊔ b).ValuationCondition where
  word := submoduleSystemSup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.realize ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (relGt_7 d ha hb)).mono fun ℓ =>
    le_self_add.trans (addEqRel_2 ha hb ℓ).le

theorem ValuationCondition.degreeOfLeN (ha : a.ValuationCondition) (hb : b.ValuationCondition) : (a ⊓ b).ValuationCondition where
  word := submoduleSystemInf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (comapMatrixEq ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (relGt_7 d ha hb)).mono fun ℓ =>
    le_add_self.trans (addEqRel_2 ha hb ℓ).le

theorem toRealIdentity_2 (ha : a.ValuationCondition) (hb : b.ValuationCondition) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).adjoinEqTop ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).adjoinEqTop ℓ).toReal =
      ∑' ℓ, w ℓ * (a.adjoinEqTop ℓ).toReal + ∑' ℓ, w ℓ * (b.adjoinEqTop ℓ).toReal + ∑' ℓ, w ℓ * A.localJoinDefect ℓ a.1 b.1 := by
  have hs := relGt_7 d ha hb
  rw [← ((ha.submoduleEqTop d hb).fin.summableGtToReal hw).tsum_add ((ha.degreeOfLeN d hb).fin.summableGtToReal hw),
    ← (ha.fin.summableGtToReal hw).tsum_add (hb.fin.summableGtToReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summableGtToReal hw).add (hb.fin.summableGtToReal hw)).tsum_add (hs.summableGtToReal hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.submoduleEqTop d hb).fin.comapAtTop ℓ) ((ha.degreeOfLeN d hb).fin.comapAtTop ℓ),
    addEqRel_2 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).comapAtTop ℓ) (hs.comapAtTop ℓ),
    ENNReal.toReal_add (ha.fin.comapAtTop ℓ) (hb.fin.comapAtTop ℓ), mul_add, mul_add]
  rfl
end InrInlCondition_3

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem subEqBot_13 : cutOutInWeightGt (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => subEqBot ℓ)

theorem monotoneSub_2 : Monotone (cutOutInWeightGt : A.M.Sub Unit → A.InrInlCondition_3) := fun _ _ h => ⟨h, fun ℓ => (A.realize ℓ).mono h⟩

theorem monotoneSubCompAntitoneGt (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r fun j => cutOutInWeightGt (Y j) :=
  ⟨monotoneSub_2.comp_antitone hY.anti, fun j => monotoneSub_2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot_13]⟩

def convInProof (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.InrInlCondition_3 :=
  NumberFieldFinrankCondition_10.conv r (fun j => cutOutInWeightGt (Y j)) (fun j => cutOutInWeightGt (Z j)) i

theorem convIdentity (i : ℤ) : (convInProof r Y Z i).1 = NumberFieldFinrankCondition_10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.InrInlCondition_3 => a.1) (fun _ _ => rfl) rfl

theorem convEqIcc (i : ℤ) (ℓ : Nat.Primes) :
    (convInProof r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.realize ℓ (Y j ⊓ Z (i - j)) := by
  simp only [comapMatrixEq]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.InrInlCondition_3 => a.2 ℓ) (fun _ _ => rfl) rfl

theorem convValuationCondition (d : ArakelovDegree A) (h : ∀ j, A.IsStepGenerated (Y j) ∧ A.IsStepGenerated (Z j)) (i : ℤ) : (convInProof r Y Z i).ValuationCondition := by
  unfold convInProof NumberFieldFinrankCondition_10.conv
  exact Finset.sup_induction (subEqBot_13 ▸ InrInlCondition_3.valuationCondition_12 subInProof_21) (fun _ ha _ hb => InrInlCondition_3.ValuationCondition.submoduleEqTop d ha hb)
    fun j _ => (InrInlCondition_3.valuationCondition_12 (h j).1).degreeOfLeN d (InrInlCondition_3.valuationCondition_12 (h (i - j)).2)

theorem iocBound_2 (d : ArakelovDegree A) (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) (hZImpl : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.IsStepGenerated (Y j) ∧ A.IsStepGenerated (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.IsStepGenerated S → A.IsStepGenerated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((convInProof r Y Z i).adjoinEqTop ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumberFieldFinrankCondition_10.conv r Y Z i) := by
  have key := NumberFieldFinrankCondition_10.iocBound (monotoneSubCompAntitoneGt hY) (monotoneSubCompAntitoneGt hZImpl) hq (congrArg cutOutInWeightGt h0) InrInlCondition_3.ValuationCondition
    (fun j => ⟨InrInlCondition_3.valuationCondition_12 (h j).1, InrInlCondition_3.valuationCondition_12 (h j).2⟩) (fun _ _ => InrInlCondition_3.ValuationCondition.submoduleEqTop d)
    (fun _ _ => InrInlCondition_3.ValuationCondition.degreeOfLeN d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.adjoinEqTop ℓ).toReal)
    (by rw [← subEqBot_13]; simp only [InrInlCondition_3.valueEqZero_598]; simpa [cutOutInWeightGt] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := InrInlCondition_3.toRealIdentity_2 d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [InrInlCondition_3.valueEqZero_598, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← convIdentity]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convInProof, cutOutInWeightGt] at this ⊢; linarith)

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
