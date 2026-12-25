module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Congr2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section posNode_2
variable {P : Type}

def posNode_2 (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (labelledTensor T y) - isAlgClosedIsLocalRing F ℓ G T y

variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0Impl : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hG0Impl

theorem posNodeIdentity (h : ProtectedCondition S T) (hT : T ≠ 0) : posNode_2 F ℓ G S y = posNode_2 F ℓ G T y := by
  rw [posNode_2, posNode_2, F.congr h,
    le_antisymm (impMonoSubset hℓ hG hG0Impl h.1 (sNeZero h hT)) (impMonoSubset hℓ hG hG0Impl h.2 hT)]

theorem posNodeBound_2 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    posNode_2 F ℓ G S y ≤ posNode_2 F ℓ G (tensorKroneckerProduct S T) y := by
  rw [posNode_2, posNode_2, F.mul _ _ y hS hT]
  linarith [addBound_206 hℓ hG hG0Impl hS hT, mBound_2 hℓ hG hG0Impl hint hT]

theorem posNodeBound {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → SInfData V} {w : SInfData V}
    (hw : ProtectedCondition w.evalEqSum (integralInProof fun i => (z i).evalEqSum)) (hS : S ≠ 0) (i : ι) :
    posNode_2 F ℓ G (tensorKroneckerProduct S (z i).evalEqSum) y ≤ posNode_2 F ℓ G (tensorKroneckerProduct S w.evalEqSum) y := by
  let r := integralInProof fun k : {k // k ≠ i} => (z k).evalEqSum
  have hr : r ≠ 0 := integralNeZero fun k => (z k).valueNeZero_31
  have hsplit : ProtectedCondition (integralInProof fun i => (z i).evalEqSum) (tensorKroneckerProduct (z i).evalEqSum r) :=
    ProtectedCondition.of_isomorphic (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : ProtectedCondition (tensorKroneckerProduct (tensorKroneckerProduct S (z i).evalEqSum) r) (tensorKroneckerProduct S w.evalEqSum) := protectedCondition (ofIsomorphicEquiv_4 ..)
    (protectedCondition_2 ⟨MaxCondition.reflImpl S, MaxCondition.reflImpl S⟩ (protectedCondition_3 (protectedCondition hw hsplit)))
  rw [← posNodeIdentity hℓ hG hG0Impl he (valueNeZero_9 hS w.valueNeZero_31)]
  exact posNodeBound_2 hℓ hG hG0Impl (valueNeZero_9 hS (z i).valueNeZero_31) hr (Integral.integralInProof fun k => (z k).valuationLeMul)

end posNode_2

theorem polynomialIdentity_36 (F G : Flat) (z : SInfData V) (y : V → EuclideanPlane) : F.val (labelledTensor z.evalEqSum y) = G.val (labelledTensor z.evalEqSum y) := by
  rw [SInfData.evalEqSum, F.integralInProof _ fun _ => neIffArbitrary _, G.integralInProof _ fun _ => neIffArbitrary _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.logCard_2, G.logCard_2]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [TensorValuation.g, TensorValuation.g, F.const _ _ fun u => hS.elim u, G.const _ _ fun u => hS.elim u]
  · rw [F.vleftIdentity, G.vleftIdentity]

private theorem aLeB_24 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem aLeB_11 {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem logPos_3 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {EvalElimCondition Wo : V → Type} [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] {O : (∀ v, EvalElimCondition v × Wo v) → ℚ}
  {y : V → EuclideanPlane} {ord : V → ℕ} {specCommRingCat_9 h j c G : ℝ}

private def equivArrowProdEquivProdArrow_2 (n : ℕ) (v : V) : (Fin n → EvalElimCondition v) × (Fin n → Wo v) ≃ (Fin n → EvalElimCondition v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] in
private theorem ordIdentity_3 (n : ℕ) (x) : ordInProof n O x = tensorPower n O fun v => equivArrowProdEquivProdArrow_2 n v (x v) := rfl

private theorem polynomialIdentity_58 (F : TensorValuation EuclideanPlane) (n : ℕ) : F.val (labelledTensor (ordInProof n O) y) = n * F.val (labelledTensor O y) := by
  rw [F.congr (ProtectedCondition.of_isomorphic _ (ordIdentity_3 n)), F.pow]

private theorem ordPolynomial {F : TensorValuation EuclideanPlane} (h0 : O ≠ 0) (hValueNonneg_4 : 0 < specCommRingCat_9) (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData O y (F.val (labelledTensor O y) - specCommRingCat_9) c)
    {n : ℕ} (hn : 1 ≤ n) : SecNilIsNilpotentSecData (ordInProof n O) y (F.val (labelledTensor (ordInProof n O) y) - specCommRingCat_9) (n * c) := by
  intro G hG
  refine injectiveSurjective _ (ordIdentity_3 n) ((intermediateFieldAdjoin_53 G ?_).finrankEqSubmodule h0 n)
  rw [polynomialIdentity_58, polynomialIdentity_58] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem mulIdentity_1461 (n : ℕ) : logCard_7 (fun v => Fin n → Wo v) = n * logCard_7 Wo := by
  simp [logCard_7, mul_sum]

variable (C : LiouvilleFlatCertificate) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : OrdUpdateCondition O ord h) (hValueNonneg_4 : 0 < specCommRingCat_9)
  (hj : 0 ≤ j) (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData O y (C.F.val (labelledTensor O y) - specCommRingCat_9) (logCard_7 Wo - j)) (hG : Flat.Vleft y ≤ G) (hG0Impl : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hValueNonneg_4 hj intermediateFieldAdjoin_53 hG hG0Impl hS

private theorem logBound_446 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.Vleft y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (posNode_2 C.F.toTensorValuation ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.vleftIdentity y).trans_le hG
  have hallImpl := (eventually_all_finset S).2 fun ℓ hℓ => FlatRealization.polynomialBound_2 (hS ℓ hℓ) hg hG0Impl hO h0 hκ.1
  filter_upwards [hallImpl, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU hcongrImpl hb hvalImpl using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hlowImpl, hupImpl⟩ := logPos_3 (mul_nonneg n.cast_nonneg hj)
  have he := ProtectedCondition.of_isomorphic _ (ordIdentity_3 (O := O) n)
  have core := logBound_135 C (he.1.valuationLeMul (hO.finrankEqSubmodule n)) (sNeZero he (valueNeZero_8 h0 n)) y (hh.ordInProof n) hValueNonneg_4
    (ordPolynomial h0 hValueNonneg_4 intermediateFieldAdjoin_53 hn1) hR ((mulIdentity_1461 n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => equivArrowProdEquivProdArrow_2 n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => hcongrImpl ℓ hℓ _, fun hNeInProof => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (posNode_2 C.F.toTensorValuation ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : ProtectedCondition (fun x => U ℓ fun v => equivArrowProdEquivProdArrow_2 n v (x v)) (U ℓ) := ProtectedCondition.of_isomorphic _ fun _ => rfl
    rw [C.F.congr hU', polynomialIdentity_58]
    exact hvalImpl ℓ hℓ (hU'.1.finrankBound.lamNeZero hNeInProof)

private theorem logLeAdd_8 : ∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G O y ≤ h + j := by
  refine aLeB_11 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.Vleft y * Real.log 4 + 1) / κ
  have hη : Flat.Vleft y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine aLeB_24 (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((logBound_446 C hO h0 hh hValueNonneg_4 hj intermediateFieldAdjoin_53 hG hG0Impl hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (posNode_2 C.F.toTensorValuation ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem OrdLogCardCondition.logLeAdd_8 (C : LiouvilleFlatCertificate) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → EuclideanPlane} {ord : V → ℕ} {specCommRingCat_9 h j G : ℝ} (hValueNonneg_4 : 0 < specCommRingCat_9) (hj : 0 ≤ j) (hG : Flat.Vleft y ≤ G)
    (hG0Impl : 0 < G) (aMemB : OrdLogCardCondition T y ord h j {F | C.F.val (labelledTensor T y) - specCommRingCat_9 ≤ F.val (labelledTensor T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G T y ≤ h + j := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, he, hh, intermediateFieldAdjoin_53⟩ := aMemB
  have hPolynomialIdentity_8 : SecNilIsNilpotentSecData O y (C.F.val (labelledTensor O y) - specCommRingCat_9) (logCard_7 Wo - j) := fun F hF =>
    intermediateFieldAdjoin_53 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (OrdOrientedTheory.logLeAdd_8 C (he.1.valuationLeMul hT) (sNeZero he h0) hh hValueNonneg_4 hj hPolynomialIdentity_8 hG hG0Impl hS)
  rw [posNodeIdentity (hS ℓ hℓ) ((C.F.vleftIdentity y).trans_le hG) hG0Impl he h0]

end ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
