module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Congr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.PolynomialBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.ExistsPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem SInfData.prodIdentity_13 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → SInfData V) :
    ∃ w : SInfData V, ProtectedCondition w.evalEqSum (integralInProof fun i => (z i).evalEqSum) := SInfDataProtectedConditionCondition.integralInProof fun i => .evalEqSum (z i)

section cl
variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0Impl : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hG0Impl

set_option linter.unusedSectionVars false

theorem mBound_2 (hT : Integral T) (h0 : T ≠ 0) : isAlgClosedIsLocalRing F ℓ G T y ≤ F.val (labelledTensor T y) := by
  have := Fact.mk hℓ
  refine ExpPolynomialCondition.mBound_2 hG0Impl ?_ h0 one_pos
  simpa [F.pow] using ExpPolynomialCondition.derivativeEqHahnSeries (F := F) (G := G) (y := y) (PadicNormCondition.mapNeZeroPowNeZero (ℓ := ℓ) (hT.finrankEqSubmodule 1))

theorem impMonoSubset (h : MaxCondition S T) (h0 : S ≠ 0) : isAlgClosedIsLocalRing F ℓ G S y ≤ isAlgClosedIsLocalRing F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Impl (h.finrankBound.lamNeZero h0) ha
  exact (hd.finrankBound_19 hG0Impl (h.finrankEqSubmodule n)).mBound_2 hG0Impl h0 hn

theorem addBound_206 (hS : S ≠ 0) (hT : T ≠ 0) : isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct S T) y ≤ isAlgClosedIsLocalRing F ℓ G S y + isAlgClosedIsLocalRing F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((atTopInProof_18 hG0Impl hS ha).and (atTopInProof_18 hG0Impl hT hb))).exists
  exact ExpPolynomialCondition.mBound_2 hG0Impl (mul_add (n : ℝ) a b ▸ (h1.kroneckerMapEqTrace hG0Impl h2).finrankBound_19 hG0Impl (ofIsomorphicEquiv_2 S T n).1) (valueNeZero_9 hS hT) hn

theorem subringIdentity_3 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : isAlgClosedIsLocalRing F ℓ G (tensorPower n T) y = n * isAlgClosedIsLocalRing F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := mulPos hG0Impl h0 ha
    refine ExpPolynomialCondition.mBound_2 hG0Impl ?_ (valueNeZero_8 h0 n) hm
    rw [mul_left_comm]
    exact (hd.finrankEqSubmodule hG0Impl n).finrankBound_19 hG0Impl
      (MaxCondition.sub' (T := tensorPower n (tensorPower m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := mulPos hG0Impl (valueNeZero_8 h0 n) ha
    have := (hd.finrankBound_19 hG0Impl (ofIsomorphicEquiv T m n).1).mulLeR hG0Impl h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem padicValRatBound_2 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G (c • T) y ≤ isAlgClosedIsLocalRing F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Impl h0 ha
  refine ExpPolynomialCondition.mBound_2 hG0Impl ?_ (smul_ne_zero hc h0) hn
  rw [show tensorPower n (c • T) = c ^ n • tensorPower n T from funext fun _ => by simp [tensorPower, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul hG0Impl (c ^ n)

theorem padicValRatIdentity_2 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : isAlgClosedIsLocalRing F ℓ G (c • T) y = isAlgClosedIsLocalRing F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (padicValRatBound_2 hℓ hG hG0Impl h0 hc) ?_
  have := padicValRatBound_2 hℓ hG hG0Impl (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem leOfForallGtImpGeOfDenseMulPosLe {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G S y ≤ isAlgClosedIsLocalRing F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Impl (h.lamNeZero h0) ha
  have := hd.rBound_12 hG hG0Impl (h.finrankEqSubmodule n) (valueNeZero_8 h0 n)
  rw [subringIdentity_3 hℓ hG hG0Impl h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem polynomialBound_2 (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, tensorPower n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (labelledTensor T y) - isAlgClosedIsLocalRing F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (labelledTensor U y) ≤ n * F.val (labelledTensor T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [atTopInProof_18 (F := F) (ℓ := ℓ) (y := y) hG0Impl h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, hvImpl⟩ :=
    hn.polynomialBound_2 hG hG0Impl (hT.finrankEqSubmodule n) (n * (F.val (labelledTensor T y) - isAlgClosedIsLocalRing F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (hvImpl h).trans_eq (by ring)⟩

private theorem polynomialBound_25 (hS : S ≠ 0) (hT : T ≠ 0) (hU : SInfDataProtectedConditionCondition U) :
    isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct S (tensorKroneckerProduct T U)) y ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct S T) y + F.val (labelledTensor U y) :=
  (impMonoSubset hℓ hG hG0Impl (ofIsomorphicEquiv_4 S T U).2 (valueNeZero_9 hS (valueNeZero_9 hT hU.lamNeZero))).trans
    ((addBound_206 hℓ hG hG0Impl (valueNeZero_9 hS hT) hU.lamNeZero).trans
      (add_le_add le_rfl (mBound_2 hℓ hG hG0Impl hU.valuationLeMul hU.lamNeZero)))

omit hℓ hG hG0Impl in
private theorem aBound_15 {a : ℝ} (h : ∀ z : SInfData V, a ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)) :
    a ≤ sInfPolynomial F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem polynomialLtS {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfPolynomial F ℓ G (T i) y < s) :
    ∃ w : SInfData V, ∀ i, T i ≠ 0 → isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct (T i) w.evalEqSum) y - F.val (labelledTensor w.evalEqSum y) < s := by
  let d (i : ι) (z : SInfData V) : ℝ := isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct (T i) z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)
  have hz (i : ι) : ∃ z : SInfData V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (aBound_15 fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : SInfData V} (hw : ProtectedCondition w.evalEqSum (tensorKroneckerProduct z.evalEqSum z'.evalEqSum)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := impMonoSubset hℓ hG hG0Impl ((MaxCondition.reflImpl (T i)).kroneckerMapEqTrace hw.1) (valueNeZero_9 hi w.valueNeZero_31)
    have h2 := polynomialBound_25 hℓ hG hG0Impl hi z.valueNeZero_31 (.evalEqSum z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.valueNeZero_31 z'.valueNeZero_31)
    simp only [d]
    linarith
  have : IsTrans (SInfData V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (SInfData V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : SInfData V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (SInfDataProtectedConditionCondition.evalEqSum z).kroneckerMapEqTrace (.evalEqSum z')
    ⟨w, key hw, key ⟨hw.1.trans (ofIsomorphicEquiv_5 _ _).1, (ofIsomorphicEquiv_5 _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : lamInProof F ℓ G y)
include ht

theorem polynomialBound_47 (h0 : T ≠ 0) (z : SInfData V) :
    sInfPolynomial F ℓ G T y ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := impMonoSubset hℓ hG hG0Impl (S := T x • w.evalEqSum) (T := tensorKroneckerProduct T w.evalEqSum) (MaxCondition.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.valueNeZero_31)
  rw [padicValRatIdentity_2 hℓ hG hG0Impl w.valueNeZero_31 hx] at h
  linarith [ht w]

private theorem polynomialBound_38 (h0 : T ≠ 0) (hU : SInfDataProtectedConditionCondition U) :
    sInfPolynomial F ℓ G T y ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T U) y - F.val (labelledTensor U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (polynomialBound_47 hℓ hG hG0Impl ht h0 w).trans
    (sub_le_sub_right (impMonoSubset hℓ hG hG0Impl ((MaxCondition.reflImpl T).kroneckerMapEqTrace hw.1) (valueNeZero_9 h0 w.valueNeZero_31)) _)

theorem polynomialBound_17 (hT : Integral T) (h0 : T ≠ 0) : sInfPolynomial F ℓ G T y ≤ F.val (labelledTensor T y) := by
  let z : SInfData V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := mBound_2 hℓ hG hG0Impl (hT.kroneckerMapEqTrace z.valuationLeMul) (valueNeZero_9 h0 z.valueNeZero_31)
  rw [F.mul _ _ y h0 z.valueNeZero_31] at h
  linarith [polynomialBound_47 hℓ hG hG0Impl ht h0 z]

theorem subIdentity_60 (h0 : T ≠ 0) : sInfPolynomial F ℓ G ((ℓ : ℚ) • T) y = sInfPolynomial F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : SInfData V) : isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct ((ℓ : ℚ) • T) z.evalEqSum) y = isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - 1 := by
    rw [show tensorKroneckerProduct ((ℓ : ℚ) • T) z.evalEqSum = (ℓ : ℚ) • tensorKroneckerProduct T z.evalEqSum from funext fun _ => mul_assoc _ _ _,
      padicValRatIdentity_2 hℓ hG hG0Impl (valueNeZero_9 h0 z.valueNeZero_31) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (aBound_15 fun z => ?_)) (aBound_15 fun z => ?_)
  · linarith [polynomialBound_47 hℓ hG hG0Impl ht (smul_ne_zero hc h0) z, key z]
  · linarith [polynomialBound_47 hℓ hG hG0Impl ht h0 z, key z]

theorem aBoundPolynomialBoundLe (h : MaxCondition S T) (h0 : S ≠ 0) : sInfPolynomial F ℓ G S y ≤ sInfPolynomial F ℓ G T y :=
  aBound_15 fun z => (polynomialBound_47 hℓ hG hG0Impl ht h0 z).trans
    (sub_le_sub_right (impMonoSubset hℓ hG hG0Impl (h.kroneckerMapEqTrace (MaxCondition.reflImpl _)) (valueNeZero_9 h0 z.valueNeZero_31)) _)

theorem addBound_347 (hS : S ≠ 0) (hT : T ≠ 0) :
    sInfPolynomial F ℓ G (tensorKroneckerProduct S T) y ≤ sInfPolynomial F ℓ G S y + sInfPolynomial F ℓ G T y := by
  refine sub_le_iff_le_add.1 (aBound_15 fun z => sub_le_comm.1 (aBound_15 fun w => ?_))
  have h1 := polynomialBound_38 hℓ hG hG0Impl ht (valueNeZero_9 hS hT) ((SInfDataProtectedConditionCondition.evalEqSum z).kroneckerMapEqTrace (.evalEqSum w))
  have h2 := impMonoSubset hℓ hG hG0Impl (S := tensorKroneckerProduct (tensorKroneckerProduct S T) (tensorKroneckerProduct z.evalEqSum w.evalEqSum)) (T := tensorKroneckerProduct (tensorKroneckerProduct S z.evalEqSum) (tensorKroneckerProduct T w.evalEqSum))
    (MaxCondition.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (valueNeZero_9 (valueNeZero_9 hS hT) (valueNeZero_9 z.valueNeZero_31 w.valueNeZero_31))
  have h3 := addBound_206 hℓ hG hG0Impl (valueNeZero_9 hS z.valueNeZero_31) (valueNeZero_9 hT w.valueNeZero_31)
  rw [F.mul _ _ y z.valueNeZero_31 w.valueNeZero_31] at h1
  linarith

theorem mulIdentity_675 (n : ℕ) (h0 : T ≠ 0) : sInfPolynomial F ℓ G (tensorPower n T) y = n * sInfPolynomial F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (aBound_15 fun z => sub_nonneg.2 ((ht z).trans (impMonoSubset hℓ hG hG0Impl ?_ z.valueNeZero_31)))
    · simpa [F.pow] using polynomialBound_17 hℓ hG hG0Impl ht (T := tensorPower 0 T) (fun _ => ⟨1, by simp [tensorPower]⟩) (valueNeZero_8 h0 0)
    · exact MaxCondition.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorKroneckerProduct, tensorPower]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : SInfData V) := subringIdentity_3 hℓ hG hG0Impl (valueNeZero_9 h0 z.valueNeZero_31) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (aBound_15 fun z => (div_le_iff₀' hn).2 ?_)) (aBound_15 fun z => ?_)
  ·
    have h1 := polynomialBound_38 hℓ hG hG0Impl ht (valueNeZero_8 h0 (n + 1)) ((SInfDataProtectedConditionCondition.evalEqSum z).finrankEqSubmodule (n + 1))
    have h2 := impMonoSubset hℓ hG hG0Impl (ofIsomorphicEquiv_2 T z.evalEqSum (n + 1)).2
      (valueNeZero_9 (valueNeZero_8 h0 _) (valueNeZero_8 z.valueNeZero_31 _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (polynomialBound_47 hℓ hG hG0Impl ht h0 z) hn.le
    have h2 := impMonoSubset hℓ hG hG0Impl (S := tensorPower (n + 1) (tensorKroneckerProduct T z.evalEqSum)) (T := tensorKroneckerProduct (tensorPower (n + 1) T) (tensorKroneckerProduct z.evalEqSum (tensorPower n z.evalEqSum)))
      ((ofIsomorphicEquiv_2 T z.evalEqSum (n + 1)).1.trans ((MaxCondition.reflImpl _).kroneckerMapEqTrace
        (MaxCondition.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (valueNeZero_8 (valueNeZero_9 h0 z.valueNeZero_31) _)
    have h3 := polynomialBound_25 hℓ hG hG0Impl (valueNeZero_8 h0 (n + 1)) z.valueNeZero_31 ((SInfDataProtectedConditionCondition.evalEqSum z).finrankEqSubmodule n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem sumLeLog_7 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfPolynomial F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    sInfPolynomial F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := polynomialLtS hℓ hG hG0Impl T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := polynomialBound_47 hℓ hG hG0Impl ht h0 w
  have h2 := sumLeLog_2 (F := F) (ℓ := ℓ) (y := y) hG0Impl (fun i => tensorKroneckerProduct (T i) w.evalEqSum) (s := s + ε + F.val (labelledTensor w.evalEqSum y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [tensorKroneckerProduct, h]))).le)
    (sumIdentity_145 T w.evalEqSum ▸ valueNeZero_9 h0 w.valueNeZero_31)
  rw [sumIdentity_145] at h1
  linarith

theorem aBoundExistsPolynomialLe {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) :
    sInfPolynomial F ℓ G S y ≤ sInfPolynomial F ℓ G T y :=
  aBound_15 fun z =>
    let ⟨_, hB⟩ := h.existsPolynomial_3 z.evalEqSum
    (polynomialBound_47 hℓ hG hG0Impl ht h0 z).trans
      (sub_le_sub_right (leOfForallGtImpGeOfDenseMulPosLe hℓ hG hG0Impl hB (valueNeZero_9 h0 z.valueNeZero_31)) _)

theorem logCard_15 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    sInfPolynomial F ℓ G (tensorKroneckerProduct T (equalityTensor (A := M) U)) y =
      sInfPolynomial F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : SInfDataProtectedConditionCondition (equalityTensor (A := M) U) := .existsEqSuccOfNeZeroCardNeZero U
  rw [← F.logCard_2]
  refine le_antisymm ((addBound_347 hℓ hG hG0Impl ht h0 hU.lamNeZero).trans
    (add_le_add le_rfl (polynomialBound_17 hℓ hG hG0Impl ht hU.valuationLeMul hU.lamNeZero))) (aBound_15 fun z => ?_)
  have h1 := polynomialBound_38 hℓ hG hG0Impl ht h0 (hU.kroneckerMapEqTrace (.evalEqSum z))
  have h2 := impMonoSubset hℓ hG hG0Impl (ofIsomorphicEquiv_4 T (equalityTensor (A := M) U) z.evalEqSum).2
    (valueNeZero_9 h0 (valueNeZero_9 hU.lamNeZero z.valueNeZero_31))
  rw [F.mul _ _ y hU.lamNeZero z.valueNeZero_31] at h1
  linarith

def vleftIdentityLeRfl : GNonnegMonoGNonnegData V where
  val T := sInfPolynomial F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.valueNonneg_17 _
  subalgebraBound_2 U := ((polynomialGNonneg F y).subalgebraBound_2 U).trans hG
  mono := aBoundPolynomialBoundLe hℓ hG hG0Impl ht
  leAntisymmKerEq := addBound_347 hℓ hG hG0Impl ht
  pow := mulIdentity_675 hℓ hG hG0Impl ht
  sum_le T _ := sumLeLog_7 hℓ hG hG0Impl ht T
  valueNonnegPolynomialLe := aBoundExistsPolynomialLe hℓ hG hG0Impl ht
  unit := logCard_15 hℓ hG hG0Impl ht
end cl

end ArithmeticProofFramework.FlatRealization
