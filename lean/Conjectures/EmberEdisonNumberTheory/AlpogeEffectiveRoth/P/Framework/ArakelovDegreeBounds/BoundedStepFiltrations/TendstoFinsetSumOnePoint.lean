module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

section OnePointZModCondition
variable (Λ : Frobenius K)

theorem valueNeZero_77 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.starPos f).ne'
theorem addEqMul_16 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [Frobenius.Q, pow_add, mul_comm]
theorem xIdentity_91 (f : ℕ) (x : OneCoordFiltration M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (valueNeZero_77 Λ f), one_smul]
theorem xIdentity_67 (f : ℕ) (x : OneCoordFiltration M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (valueNeZero_77 Λ f), one_smul]

theorem addIdentity_219 (f e : ℕ) (s : OnePoint K) : Λ.down (f + e) s = Λ.down f (Λ.down e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem addIdentity_533 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.down (f + e) s) = Λ.down f s := by
  rw [add_comm, addIdentity_219, Λ.sIdentity_5]

def onePoint_14 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.down f, Function.LeftInverse.injective (Λ.sIdentity_5 f)⟩

def lab (f : ℕ) (x : OneCoordFiltration M) : OneCoordFiltration M := (Λ.Q f)⁻¹ • roundedTruncation (f * Λ.q ^ f) (Λ.Q f • x)

def TendstoFinsetSumCondition (f : ℕ) (w : Fin k → OneCoordFiltration M) (R : ℕ) : Prop := ∀ v, IsIntegerStepWithin (Λ.Q f • w v) R

theorem labGt_4 (f : ℕ) (y : Fin k → OneCoordFiltration M) : TendstoFinsetSumCondition Λ f (fun v => lab Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [lab, xIdentity_91]
  exact rangeStepIdentity _ _

variable {Λ} in
theorem TendstoFinsetSumCondition.lift {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (e : ℕ) : TendstoFinsetSumCondition Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [addEqMul_16, mul_smul]
    exact (h v).smul _

theorem distBound_122 (f : ℕ) (x : OneCoordFiltration M) : dist x (lab Λ f x) ≤ √M.mass / Λ.Q f + dist x (x.truncate f) := by
  have clip : (Λ.Q f • x).truncate (f * Λ.q ^ f : ℕ) = Λ.Q f • x.truncate f := by
    rw [← L2Filtration.mulIdentity_66 (valueNeZero_77 Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.truncate f) (lab Λ f x) ≤ √M.mass / Λ.Q f := by
    rw [← xIdentity_67 Λ f (x.truncate f), lab, RadialMetricAction.distIdentity, roundedTruncation, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((L2Filtration.distLeMul one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.truncate f) (lab Λ f x)]

variable [Infinite K]

def existsNumberFieldFinrank (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → OneCoordFiltration M) (R : ℕ) (s : OnePoint K) : OneCoordFiltration M :=
  (Λ.Q f)⁻¹ • dualNumber_5 (nd.trans (onePoint_14 Λ f)) (fun v => Λ.Q f • w v) R (Λ.down f s)

def tendstoFinsetSum (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (s : OnePoint K) (f : ℕ) : OneCoordFiltration M :=
  existsNumberFieldFinrank Λ f nd y (f * Λ.q ^ f) s

theorem labIdentity_18 (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (s : OnePoint K) (f : ℕ) :
    tendstoFinsetSum Λ nd y s f = existsNumberFieldFinrank Λ f nd (fun v => lab Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [tendstoFinsetSum, existsNumberFieldFinrank, existsNumberFieldFinrank, dualNumber_5, reflElimEq _ _ _ _ _ (valueEqZero_181 _ _ _) fun v => ?_]
  rw [lab, xIdentity_91, (rangeStepIdentity _ _).zIdentity]
  rfl

variable {Λ} in
theorem distBound_221 {f R R' : ℕ} {w w' : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (h' : TendstoFinsetSumCondition Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (existsNumberFieldFinrank Λ f nd w R s) (existsNumberFieldFinrank Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [existsNumberFieldFinrank, existsNumberFieldFinrank, RadialMetricAction.distIdentity]
  refine (mul_le_mul_of_nonneg_left (distBound_121 ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).zIdentity, (h' v).zIdentity, ← RadialMetricAction.distIdentity, xIdentity_67, xIdentity_67]
end OnePointZModCondition

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Frobenius.ofPerfectRing K p

omit [Infinite K] in
theorem powIdentity_74 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem tendstoGtAtTop_46 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [powIdentity_74, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendstoGtLab (x : OneCoordFiltration M) : Tendsto (fun f => lab Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (distBound_122 Λ f x)) ?_)
  simpa using ((tendstoGtAtTop_46 (K := K) p).const_div_atTop √M.mass).add (L2Filtration.tendstoGtDist_2 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → OneCoordFiltration M) (s : OnePoint K)
variable {p}

theorem powIdentity_120 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (e : ℕ) :
    existsNumberFieldFinrank Λ (f + e) nd w (p ^ e * R) s = existsNumberFieldFinrank Λ f nd w R s := by
  rw [existsNumberFieldFinrank, existsNumberFieldFinrank, valuationBoundIdentity_21 (nd.trans (onePoint_14 Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (aEqZero_2 := nd.trans (onePoint_14 Λ (f + e))) (fun v => (addIdentity_533 Λ f e _).symm) fun v => ?_, addIdentity_533,
    ← powIdentity_74 (K := K), addEqMul_16, mul_inv_rev, mul_smul, xIdentity_67]
  rw [(h v).zIdentity, ← powIdentity_74 (K := K), ← mul_smul, ← addEqMul_16]
  exact (h.lift e v).zIdentity

theorem distBound_205 {f f' R R' : ℕ} {w w' : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (h' : TendstoFinsetSumCondition Λ f' w' R') :
    dist (existsNumberFieldFinrank Λ f nd w R s) (existsNumberFieldFinrank Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← powIdentity_120 nd s h f', ← powIdentity_120 nd s h' f, add_comm f' f]
  exact distBound_221 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem distBound_189 (f f' : ℕ) :
    dist (tendstoFinsetSum Λ nd y s f) (tendstoFinsetSum Λ nd y' s f') ≤ ∑ v, dist (lab Λ f (y v)) (lab Λ f' (y' v)) := by
  rw [labIdentity_18, labIdentity_18]
  exact distBound_205 nd s (labGt_4 Λ f y) (labGt_4 Λ f' y')

theorem cauchySeqInProof_5 : CauchySeq (tendstoFinsetSum Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => distBound_189 nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendstoGtLab p (y v)).comp tendsto_fst).dist ((tendstoGtLab p (y v)).comp tendsto_snd)

variable (p) in
def haveILimUnder_2 : OneCoordFiltration M :=
  haveI : Nonempty (OneCoordFiltration M) := ⟨0⟩
  limUnder atTop (tendstoFinsetSum Λ nd y s)

variable (p) in
theorem tendstoAtTop_7 : Tendsto (tendstoFinsetSum Λ nd y s) atTop (𝓝 (haveILimUnder_2 p nd y s)) :=
  haveI := L2Filtration.completeSpace (L := OneCoordSub M)
  (cauchySeqInProof_5 nd y s).tendsto_limUnder

theorem distBound_231 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) :
    dist (haveILimUnder_2 p nd y s) (existsNumberFieldFinrank Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendstoAtTop_7 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendstoGtLab p (y v)).dist tendsto_const_nhds) fun n => by
      rw [labIdentity_18]
      exact distBound_205 nd s (labGt_4 Λ n y) h

theorem distLeZeroDistBoundEq {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) : haveILimUnder_2 p nd w s = existsNumberFieldFinrank Λ f nd w R s :=
  dist_le_zero.1 (by simpa using distBound_231 nd w s h)

variable (p)

theorem distBound_157 : dist (haveILimUnder_2 p nd y s) (haveILimUnder_2 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendstoAtTop_7 p nd y s).dist (tendstoAtTop_7 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendstoGtLab p (y v)).dist (tendstoGtLab p (y' v))) fun n =>
      distBound_189 nd y y' s n n

theorem tendstoGt_24 {α : Type*} {l : Filter α} {w : α → Fin k → OneCoordFiltration M} {y : Fin k → OneCoordFiltration M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => haveILimUnder_2 p nd (w n) s) l (𝓝 (haveILimUnder_2 p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => distBound_157 p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
