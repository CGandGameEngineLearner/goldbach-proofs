module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace CoeffConditionEvalEvalCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem matrixIdentity_819 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (s : OnePoint K) : conePairing (frobeniusLimit p N z s) n' = ∑ v ∈ N, conePairing (z v) n' := by
  have sum : ∑ v ∈ N, conePairing (z v) n + ∑ v ∈ N, conePairing (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hvImpl => (hn.sEqStep _).1 (hk v hvImpl)
  linarith [matrixBound_6 p N z s n, matrixBound_6 p N z s n', hn.matrixNonpos (frobeniusLimit p N z s)]

theorem powIdentity_346 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    radius (frobeniusLimit p N z s ⊞₂ a • n') ^ 2 = radius (frobeniusLimit p N z s' ⊞₂ a • n') ^ 2 := by
  rw [powEqMatrix, powEqMatrix, matrixIdentity_2, matrixIdentity_2, matrixIdentity_819 hn hk, matrixIdentity_819 hn hk,
    sqEqSqValueNonnegEq p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem continuousGtPow {X : Type*} [MetricSpace X] [RadialMetricAction X] : Continuous fun x : X => radius x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem continuousOnePoint_3 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => submoduleInProof_34 p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (submoduleInProof_52 p N z').filterLeDist (submoduleInProof_52 p N z)) ?_
  simpa using lim.tendsto z

theorem continuousGt_7 (s : OnePoint K) : Continuous fun ξ : MonotoneCharZeroCondition p M => ξ.ringHomBound s :=
  (LipschitzWith.mk_one fun ξ η => submonoidEnd.distBound_21 ξ η s).continuous

theorem continuousGt_19 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : Continuous fun ξ : MonotoneCharZeroCondition p M => ξ.subInProof_12 f s c :=
  (LipschitzWith.mk_one fun ξ η => submonoidEnd.distBound_68 ξ η f s c).continuous

theorem continuousOnePoint_2 (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => frobeniusLimit p N z s := by
  simp only [← submoduleIdentity_2]
  exact (continuousGt_7 s).comp (continuousOnePoint_3 N)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuousGtOnePoint [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => onePoint_6 p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]

def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 + ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
    p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2)

def onePointValuationBound (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z j)).subInProof_12 f OnePoint.infty c

def rhs (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p (onePointValuationBound f c z)) s ⊞₂ (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z') ^ 2

theorem onePointGt (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j) :=
  (continuousOnePoint_3 _).comp (continuousGtOnePoint fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem onePointGt_2 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b) :=
  (continuousOnePoint_3 _).comp (continuousGtOnePoint fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem continuousLhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuousGtPow.comp (onePointGt z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuousGtPow.comp (onePointGt_2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      continuousGtPow.comp (continuous_apply_apply j a))))

theorem continuousRhs (f : ℕ) (c : TopIntSmulSubData M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => frobeniusLimit p (onePoint_7 p K) (onePoint_6 p (onePointValuationBound f c z)) s := (continuousOnePoint_2 _ s).comp
    (continuousGtOnePoint fun j => (continuousGt_19 f _ c).comp (onePointGt _ j))
  have box := continuousGt.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z')))
  exact continuousGtPow.comp box

theorem rhsIdentity_2 (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact powIdentity_346 c.topInProof (fun v _ => submonoidEnd.submonoidEndComapBound _ f _ c) _ s s'

section StepLogCondition
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) (e : ℕ)
include hy

theorem powEqImage (s : OnePoint K) : frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) s =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • onePointData (onePoint_7 p K) (onePoint_6 p y) R (pNeNatDegree p e s) := by
  have hQ : (Frobenius.ofPerfectRing K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((Frobenius.ofPerfectRing K p).starPos e).ne'
  have fr := powIdentity_16 p (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, onePoint_6, smul_inv_smul₀ ne] at fr
  rw [← rangeConditionDataEq p _ (onePoint_6 p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem onePointEqValuationBound_2 : submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) e :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submoduleIdentity_2, powEqImage hy, submonoidEnd.matrixMatrixIdentityEq]; rfl

theorem onePointEqValuationBound : radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t)) =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ * radius (onePointData (onePoint_7 p K) (onePoint_6 p y) R OnePoint.infty) := by
  rw [submoduleIdentity_7 p _ _ OnePoint.infty, powEqImage hy, valuationIdentity_3]
  rfl
end StepLogCondition

omit [Algebra (ZMod p) K] in
theorem addIdentity_366 {Λ : Frobenius K} (ξ : submonoidEnd Λ M) (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (i : ℕ) (c' : TopIntSmulSubData M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.subInProof_12 (f + i) s c' = ξ.subInProof_12 f s c := by
  induction i generalizing c' with
  | zero => exact ξ.submonoidEndIsomorphicEq f s c c' 0 (by simpa [Frobenius.Q] using hz) (by simpa [Frobenius.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, Frobenius.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.smulIdentity_10 (f + i)]
    refine ξ.submonoidEndIsomorphicEq _ s _ c' 0 ?_ ?_
    · simpa [TopIntSmulSubData.smul, step] using hz
    · simpa [TopIntSmulSubData.smul, step] using hz'

section Plane
variable {f i : ℕ} {c : TopIntSmulSubData M} {P : ComputableIrreducibleCondition p M} (hz : P.c.z = (Frobenius.ofPerfectRing K p).Q i • c.z)
  (hz' : P.c.z' = (Frobenius.ofPerfectRing K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem xIdentity_67 (f i : ℕ) (x : M.F) :
    ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • x = ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (Frobenius.ofPerfectRing K p).Q i • x := by
  rw [smul_smul, show (Frobenius.ofPerfectRing K p).Q (f + i) = (Frobenius.ofPerfectRing K p).Q f * (Frobenius.ofPerfectRing K p).Q i by
    simp [Frobenius.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((Frobenius.ofPerfectRing K p).starPos i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem onePointIdentity_36 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    onePoint_12 (t • z₀) (fun j a => t • z j a) j = onePoint_6 p fun u => t • u.elim z₀ (z j) :=
  congrArg (onePoint_6 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem onePointIdentity_42 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    onePoint_13 (fun j a => t • z j a) a b = onePoint_6 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (onePoint_6 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem elimInProof_111 (P : ComputableIrreducibleCondition p M) (j t : OnePoint (ZMod p)) : IsIntegerStepWithin (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem lhsEqValuationBound : lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) =
    (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
      p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (radius <| submoduleInProof_34 p (onePoint_7 p K) ·) (onePointIdentity_36 _ P.c.z P.z j)).trans
    (onePointEqValuationBound (elimInProof_111 P j) (f + i))
  have off := fun a b => (congrArg (radius <| submoduleInProof_34 p (onePoint_7 p K) ·) (onePointIdentity_42 _ P.z a b)).trans
    (onePointEqValuationBound (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [xIdentity_67 f i, ← hz, lhs]
  simp only [star, off, valuationIdentity_3, mul_pow, ← Finset.mul_sum, ComputableIrreducibleCondition.onePointOnePoint, ComputableIrreducibleCondition.onePointInfty_2]
  simp only [onePoint_12, onePoint_13, NNReal.coe_inv]
  ring

include hz hz' in
theorem valuationBoundIdentity_35 (j : OnePoint (ZMod p)) : onePointValuationBound f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) j =
    ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.H j := by
  rw [onePointValuationBound, xIdentity_67 f i, ← hz, onePointIdentity_36, onePointEqValuationBound_2 (elimInProof_111 P j), submonoidEnd.submonoidEndComapBoundEq,
    ← addIdentity_366 _ f _ c i P.c hz hz', SaturatedFiltration.oneNeZeroIdentity]
  rfl

include hz hz' in
theorem rhsEqValuationBound (hH : ∀ j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * radius P.AddSubmonoidIsFormCondition ^ 2 := by
  rw [rhs, funext (valuationBoundIdentity_35 hz hz'), powEqImage hH, xIdentity_67 f i, ← hz', smul_comm, ← boxIdentity, valuationIdentity_3, mul_pow]
  rfl
end Plane

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendstoGtDist_7 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ •
    roundedTruncation (p ^ (f + i) * (A + i)) ((Frobenius.ofPerfectRing K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.truncate (A + i : ℕ))) atTop (𝓝 0) :=
    (L2Filtration.tendstoGtDist_2 x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have cellInProof : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.mass) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.mass
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using cellInProof.add clip))
  have ne := ((Frobenius.ofPerfectRing K p).starPos (f + i)).ne'
  have round := L2Filtration.distLeMul (θ := 0) one_pos ((Frobenius.ofPerfectRing K p).Q (f + i) • x.truncate (A + i : ℕ))
  refine (dist_triangle _ (x.truncate (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [roundedTruncation, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (Frobenius.ofPerfectRing K p).Q (f + i) from rfl, L2Filtration.mulIdentity_66 ne,
    ← inv_smul_smul₀ ne (x.truncate (A + i : ℕ)), RadialMetricAction.distIdentity, inv_smul_smul₀ ne, dist_comm]
  simp only [Frobenius.Q, Frobenius.ofPerfectRing, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

def approx (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : ComputableIrreducibleCondition p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).topInProof,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := roundedTruncation (p ^ (f + i) * (c.R + i)) ((Frobenius.ofPerfectRing K p).Q (f + i) • z j a)
  int _ _ := rangeStepIdentity _ _

theorem lhsLeRhs (count : ∀ P : ComputableIrreducibleCondition p M, ∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
      p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2) ≤ radius P.AddSubmonoidIsFormCondition ^ 2)
    (hH : ∀ (P : ComputableIrreducibleCondition p M) j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have lim : Tendsto (fun i j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendstoGtDist_7 f c.R (z j a)
  rw [rhsIdentity_2 f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((continuousLhs _).tendsto z).comp lim)
    (((continuousRhs f c _).tendsto z).comp lim) fun i => ?_
  refine ((lhsEqValuationBound (P := approx f c z i) rfl).trans_le ?_).trans_eq (rhsEqValuationBound rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end CoeffConditionEvalEvalCondition
end ArithmeticProofFramework.ResidueGeometry
