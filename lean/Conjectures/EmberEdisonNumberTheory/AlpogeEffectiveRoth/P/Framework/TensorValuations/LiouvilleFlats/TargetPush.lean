module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.TargetLeLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.ExpLen

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

noncomputable def euclideanSpaceSingle_2 (l : weierstrassCurveSubmodule) : EuclideanPlane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace IntegralPushTheory

variable {m : ℕ}

def distBound_126 (m : ℕ) (e b : Bool) : TendstoFinsetSumCondition m := distBound_6 m (!b) (e != b)

def wittVector_3 (m : ℕ) (A : Type) [DecidableEq A] : (TendstoFinsetSumCondition m → Bool → A) → ℚ := logIdentity (distBound_126 m) fun _ => A

def srcStrictBound (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (TendstoFinsetSumCondition m → (mvPolynomialMatrix (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorKroneckerProduct (push elimCenterInvariant (evalIdentity_9 (2 * m) A)) (wittVector_3 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem polynomialEqLog_2 [Nonempty A] (F : TensorValuation (TendstoFinsetSumCondition m)) :
    F.val (labelledTensor (wittVector_3 m A) id) = distBound_61 F.d * Real.log (Fintype.card A) := by
  rw [wittVector_3, F.logIdentity]
  simp only [Fintype.sum_bool, distBound_126, distBound_61, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem logLePolynomial [Nonempty A] {g : ℕ} (F : TensorValuation P) (y : mvPolynomialMatrix g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (labelledTensor (evalIdentity_9 g A) y) := by
  rw [← F.logIdentity (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : mvPolynomialMatrix g)) (fun _ => A) y]
  refine F.finrankBound (IsRationalTensorRestriction.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [logIdentity, evalIdentity_9, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem distIdentity_106 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (withLpToLp (elimCenterInvariant (i, false, j))) (withLpToLp (elimCenterInvariant (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [withLpToLp, elimCenterInvariant, Real.dist_eq] <;> field_simp <;> ring

theorem distEqMul_9 (hm : 0 < m) (a b : Bool) :
    dist (withLpToLp (distBound_6 m a b)) (withLpToLp (distBound_6 m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [withLpToLp, distBound_6, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem logLeComapSubmodule [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.comapSubmodule withLpToLp).val (labelledTensor (srcStrictBound m A B) id) := by
  have h1 : evalIdentity_9 (2 * m) A ≠ 0 := fun h => by
    simpa [evalIdentity_9] using congrFun h fun _ => Classical.arbitrary A
  have h2 : wittVector_3 m B ≠ 0 := fun h => by
    simpa [wittVector_3, logIdentity] using congrFun h fun _ _ => Classical.arbitrary B
  rw [srcStrictBound, TensorValuation.mul _ _ _ _ (pushNeZero h1 _) h2, polynomialEqLog_2, TensorValuation.push']
  refine add_le_add (le_trans (le_of_eq ?_) (logLePolynomial _ _)) (le_of_eq ?_)
  · simp only [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist, Function.comp, id, distIdentity_106 hm]
    simp
    ring
  · have h3 := distEqMul_9 hm true true
    have h4 := distEqMul_9 hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [distBound_61, TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem coeffEqMvPolynomial [Nonempty Q] (D : (weierstrassCurveSubmodule → Q) → ℚ) : ∃ D' : (weierstrassCurveSubmodule → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : weierstrassCurveSubmodule → P), F.val (labelledTensor D' y) = F.val (labelledTensor D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.valueNonneg_3 _)
    have h := F.finrankBound (S := fun _ : weierstrassCurveSubmodule → Q => 1) (T := equalityTensor (A := Unit) univ)
      (IsRationalTensorRestriction.sub' (fun _ _ => ()) fun _ => by simp [equalityTensor]) y
    simpa [F.mvPolynomialIdentity] using h
  · obtain ⟨q, hq, hint⟩ := cNeNatAbs D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def framePre (m : ℕ) (D : (weierstrassCurveSubmodule → Q) → ℚ) : (TendstoFinsetSumCondition m → Σ _ : LamDenseIsDenseLamData (2 * m), weierstrassCurveSubmodule → Q) → ℚ :=
  sumMemSubmodule (X := fun (_ : LamDenseIsDenseLamData (2 * m)) (_ : TendstoFinsetSumCondition m) => weierstrassCurveSubmodule → Q) fun α => push (target α) D

theorem integralFramePre {D : (weierstrassCurveSubmodule → Q) → ℚ} (h : Integral D) : Integral (framePre m D) :=
  Integral.sumMemSubmodule fun _ => h.push _

theorem framePreNeZero (hm : 0 < m) {D : (weierstrassCurveSubmodule → Q) → ℚ} (h : D ≠ 0) : framePre m D ≠ 0 :=
  (MaxCondition.subInProof_44 _ fun _ => ⟨0, by omega⟩).finrankBound.lamNeZero (pushNeZero h _)

theorem polynomialBound_13 (F : TensorValuation (TendstoFinsetSumCondition m)) (D : (weierstrassCurveSubmodule → Q) → ℚ) (α : LamDenseIsDenseLamData (2 * m)) :
    F.val (labelledTensor D (target α)) ≤ F.val (labelledTensor (framePre m D) id) := by
  refine le_trans (le_of_eq ?_) (F.isEmptyOrNonemptyFinrankBoundLe _ id α)
  rw [F.push']
  rfl

theorem targetEqWithLp (hm : 0 < m) (α : LamDenseIsDenseLamData (2 * m)) (l : weierstrassCurveSubmodule) :
    withLpToLp (target α l) = euclideanSpaceSingle_2 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [withLpToLp, target, euclideanSpaceSingle_2] <;> field_simp <;> ring
  · simp [withLpToLp, target, euclideanSpaceSingle_2, h]
    field_simp
    ring

end

def liouvilleInProof_71 (m : ℕ) : Finset (TendstoFinsetSumCondition m × TendstoFinsetSumCondition m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (distBound_6 m a b, distBound_6 m (!a) (!b))}

noncomputable def distInProof_3 (e : TendstoFinsetSumCondition m × TendstoFinsetSumCondition m) : ℝ := dist (withLpToLp e.1) (withLpToLp e.2)

theorem distPos (hm : 0 < m) : ∀ e ∈ liouvilleInProof_71 m, 0 < distInProof_3 e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : EuclideanPlane => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem injectivePos (hm : 0 < m) : (liouvilleInProof_71 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [distBound_6] at this
    omega

theorem evalIffInvNonneg (F : TensorValuation (TendstoFinsetSumCondition m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ liouvilleInProof_71 m, F.d e.1 e.2 ≤ s * distInProof_3 e) :
    DistBoundDistCondition (F.evalIff s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.evalIffEqMul, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.valueEqZero_35, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem valuationIdentity_23 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (weierstrassCurveSubmodule → Q) → ℚ),
      (F.comapSubmodule withLpToLp).val (labelledTensor (framePre m D) id) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.comapSubmodule withLpToLp).val (labelledTensor (expLen (liouvilleInProof_71 m) distInProof_3 u) id) ≤ u + c := by
  set G : ℝ := ∑ v : TendstoFinsetSumCondition m, dist (withLpToLp (0 : TendstoFinsetSumCondition m)) (withLpToLp v)
  set L : ℝ := ∑ e : TendstoFinsetSumCondition m × TendstoFinsetSumCondition m, distInProof_3 e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (LamDenseIsDenseLamData (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(liouvilleInProof_71 m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (LamDenseIsDenseLamData (2 * m))) + (L + G * Real.log #(liouvilleInProof_71 m)), fun F => ?_⟩
  have hg : (F.comapSubmodule withLpToLp).g (id : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m) ≤ G := by
    simpa [F.d_eq_dist] using (F.comapSubmodule withLpToLp).sumBound_31 (id : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.comapSubmodule withLpToLp).logBound_24 _ id (F.valueNonneg_3 (labelledTensor D euclideanSpaceSingle_2)) fun α => le_of_eq ?_).trans ?_
    · rw [TensorValuation.push', TensorValuation.comapSubmoduleIdentity_14,
        ← F.evalIdentity_10 (labelledTensor D euclideanSpaceSingle_2) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => targetEqWithLp hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.comapSubmodule withLpToLp).polynomialExpLen hu hL fun e he => ⟨distPos hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := distInProof_3) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end IntegralPushTheory

end ArithmeticProofFramework
