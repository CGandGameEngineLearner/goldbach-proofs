module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.IsClosedIInterProdPUnit
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ToLexIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def supIdentity (B J : Type) (R : LabelledTensor P₀) : FamIsClosedIInterData (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, FamImpl.famInProof_6 B R.T, Sum.inl ∘ R.y⟩

structure PosMatrixSubData (F : TensorValuation P₀) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : LabelledTensor P₀, R.T ≠ 0 → (supIdentity B J R).Le w.1 → F.val R ≤ w.2

def valuationBound_9 (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) (U : FamIsClosedIInterData (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : LabelledTensor P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (supIdentity B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def rangeIdentity_5 (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) (U : FamIsClosedIInterData (P₀ ⊕ J) B) : ℝ := sSup (valuationBound_9 F G 𝒲 U)

theorem tEqFam {V : Type} {X : V → Type} (T : FamImpl B Unit Unit V X) : T = FamImpl.famInProof_6 B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem famIdentity_19 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → FamImpl B Z W V X) (U : FamImpl B Z' W' V' X') : famInProof_8 (∑ i ∈ s, T i) U = ∑ i ∈ s, famInProof_8 (T i) U := by
  funext z w x; simp only [famInProof_8, singleIdentity_2, Finset.sum_apply, sum_mul]

theorem famIdentity_11 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : FamImpl B Z W V X)
    (U : FamImpl B Z' W' V' X') : famInProof_8 (S + T) U = famInProof_8 S U + famInProof_8 T U := by
  funext z w x; simp only [famInProof_8, singleIdentity_2, Pi.add_apply, add_mul]

variable {F : TensorValuation P₀} {𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (defaultInProof_2 : PosMatrixSubData F 𝒲)

theorem rangeIdentityNonneg (U : FamIsClosedIInterData (P₀ ⊕ J) B) : 0 ≤ rangeIdentity_5 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem powBoundInProof_61 {U : FamIsClosedIInterData (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : LabelledTensor P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (supIdentity B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : rangeIdentity_5 F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ hG0Impl hG defaultInProof_2

theorem bddAboveValuationBound (U : FamIsClosedIInterData (P₀ ⊕ J) B) : BddAbove (valuationBound_9 F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : ZXCondition (FamImpl.famInProof_6 B R.T) (Sum.inl ∘ R.y) (famInProof_8 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [tEqEvalIdentity U.T, famIdentity_19] at H'
  obtain ⟨S, hS, H'⟩ := H'.mulEqSupport_2
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.infinitePlaceLeLogHeight (fun i => S i default default) R.y (s := w.2) (fun i hi => defaultInProof_2.bound w hw
    (labelledTensor (S i default default) R.y) hi (FamIsClosedIInterData.Le.trans (T := U.existsEncArr (evalIdentity_2 i _) * w.1) (by
      have := H' i
      rwa [tEqFam (S i)] at this) (((U.evalIdentity_77 i _).zXCondition _).trans w.1.zXCondition_9))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hG0Impl]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem expLeRangeIdentity_2 {U : FamIsClosedIInterData (P₀ ⊕ J) B} (R : LabelledTensor P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (supIdentity B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ rangeIdentity_5 F G 𝒲 U :=
  le_csSup (bddAboveValuationBound p₀ hG0Impl hG defaultInProof_2 U) ⟨R, w, hw, h0, H, rfl⟩

theorem rangeIdentity_146 : MonoFamIsClosedIInterData (rangeIdentity_5 F G 𝒲) where
  nonneg := rangeIdentityNonneg
  mono S T h := powBoundInProof_61 (rangeIdentityNonneg T) fun R w hw h0 H => expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 R hw h0 (H.trans (h.zXCondition _))
  add S T T' := by
    refine powBoundInProof_61 (add_nonneg (rangeIdentityNonneg _) (rangeIdentityNonneg _)) fun R w hw h0 H => ?_
    have H' : ZXCondition (FamImpl.famInProof_6 B R.T) (Sum.inl ∘ R.y) (famInProof_8 (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [famIdentity_11] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.sEqZXCondition
    rw [tEqFam R₁] at H₁
    rw [tEqFam R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := S.existsEncArr T) (labelledTensor (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := S.existsEncArr T') (labelledTensor (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (labelledTensor (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (labelledTensor T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (rangeIdentityNonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (rangeIdentityNonneg _)
    have := mul_le_mul_of_nonneg_right (F.expBound_68 _ _ R.y (hG _ _) hG0Impl h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem rangeIdentityEqOne : rangeIdentity_5 F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (powBoundInProof_61 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [defaultInProof_2.bound w hw R h0 (H.trans w.1.zXCondition_9)]) hG0Impl.le
  · obtain ⟨w, hw, h0, hs⟩ := defaultInProof_2.one
    have H := (FamIsClosedIInterData.logBound_2 h0).trans w.1.zXCondition_7
    refine le_trans ?_ (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (labelledTensor (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (ZXCondition.trans
        (ZXCondition.zXConditionY (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.valueNonneg_3 _) hG0Impl.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) hG0Impl.le))

theorem rangeIdentityLeExp_2 (A : LabelledTensor P₀) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    rangeIdentity_5 F G 𝒲 (supIdentity B J A * U) ≤ Real.exp (F.val A / G) * rangeIdentity_5 F G 𝒲 U := by
  refine powBoundInProof_61 (mul_nonneg (Real.exp_pos _).le (rangeIdentityNonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', h0Impl, H', hle⟩ := zXConditionDistinct F p₀ (H.trans (FamIsClosedIInterData.equivProdAssoc ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (labelledTensor R' _) hw h0Impl H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hG0Impl.le)) (Real.exp_pos _).le

theorem expLeRangeIdentity (A : LabelledTensor P₀) (hA : A.T ≠ 0) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * rangeIdentity_5 F G 𝒲 U ≤ rangeIdentity_5 F G 𝒲 (supIdentity B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine powBoundInProof_61 (div_nonneg (rangeIdentityNonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (supIdentity B J (labelledTensor (singleIdentity_2 A.T R.T) (Sum.elim A.y R.y))).Le (supIdentity B J A * supIdentity B J R) :=
    ZXCondition.zXConditionY (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 _ hw (singleIdentityNeZero hA h0) (H'.trans ((H.pivotInProof _).trans (FamIsClosedIInterData.zXCondition_10 ..)))
  rwa [polynomialIdentity_29 F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem rangeIdentityLeExp {w} (hw : w ∈ 𝒲) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    rangeIdentity_5 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * rangeIdentity_5 F G 𝒲 U := by
  refine powBoundInProof_61 (mul_nonneg (Real.exp_pos _).le (rangeIdentityNonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := defaultInProof_2.mul w hw w' hw'
  have := expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 R hw'' h0
    (H.trans ((FamIsClosedIInterData.equivProdAssoc ..).trans ((FamIsClosedIInterData.actInProof_10 ..).trans (H'.pivotInProof U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hG0Impl.le))
    (Real.exp_pos _).le

theorem intermediateFieldEqAlgebraMap : ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := rangeIdentity_146 p₀ hG0Impl hG defaultInProof_2
  have h1 : ∀ U, rangeIdentity_5 F G 𝒲 (1 * U) = rangeIdentity_5 F G 𝒲 U := fun U => hm.congr U.zXCondition_9 U.zXCondition_7
  let R : Set (ℝ × FamIsClosedIInterData (P₀ ⊕ J) B × ℝ × FamIsClosedIInterData (P₀ ⊕ J) B) := {r |
    (∃ A : LabelledTensor P₀, r = (1, supIdentity B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : LabelledTensor P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, supIdentity B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, idealIdentity⟩ := (coneGtSize.aevalEqRange R).finInf (f := rangeIdentity_5 F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [rangeIdentityLeExp_2 p₀ hG0Impl hG defaultInProof_2 A U, expLeRangeIdentity p₀ hG0Impl hG defaultInProof_2 A hA U, rangeIdentityLeExp p₀ hG0Impl hG defaultInProof_2 hw U]⟩
    (rangeIdentityEqOne p₀ hG0Impl hG defaultInProof_2)
  obtain ⟨ψ, hψ⟩ := logIdentity_36 hG0Impl hg g1 idealIdentity
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, valueEqZero_198, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨labelledTensor T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨labelledTensor T y, h0, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at a b
    refine (hψ (supIdentity B J (labelledTensor T y)) (famIff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ hG0Impl.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ MonoFamIsClosedIInterData.mono hg _ _ (FamIsClosedIInterData.logBound_2 h0))
    rw [hψ _ h0, ← le_div_iff₀' hG0Impl, Real.log_le_iff_le_exp hp]
    exact a

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
