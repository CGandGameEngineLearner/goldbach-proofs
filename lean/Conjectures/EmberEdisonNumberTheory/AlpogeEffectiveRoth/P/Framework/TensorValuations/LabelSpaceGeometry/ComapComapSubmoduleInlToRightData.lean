module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.SubMul

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def eNNRealLeBall (F : TensorValuation P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : LabelledTensor (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x

variable (F : TensorValuation P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem valueNonneg_114 (hw : ∀ ω, 0 ≤ w ω) (x : LabelledTensor (P ⊕ Z)) : 0 ≤ eNNRealLeBall F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (TensorValuation.valueNonneg_3 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem polynomialIdentity_20 (x : LabelledTensor (P ⊕ Z)) : eNNRealLeBall F w σ (labelledTensor (push x.y x.T) id) = eNNRealLeBall F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.comapSubmodule (Sum.elim id (σ ω))).push' x.y x.T id)

theorem polynomialIdentity_32 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    eNNRealLeBall F w σ (labelledTensor (tensorKroneckerProduct S T) id) = eNNRealLeBall F w σ (labelledTensor S id) + eNNRealLeBall F w σ (labelledTensor T id) := by
  simp only [eNNRealLeBall, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (TensorValuation.mul _ S T id hS hT)

theorem valueEqZero_305 : eNNRealLeBall F w σ (labelledTensor (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.comapSubmodule (Sum.elim id (σ ω))).mvPolynomialIdentity (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : equalityTensor (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [equalityTensor]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem polynomialBound_45 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (labelledTensor (valuationSubringInProof.cjImpl f W) id) ≤ F.val (labelledTensor W (Sum.elim id s)) := by
  refine le_trans ?_ (F.finrankBound (S := valuationSubringInProof.natDegreeEqQ Z (valuationSubringInProof.cjImpl f W)) (elimEquiv f W) (Sum.elim id s))
  exact F.valueNonnegNeIffLe (Sum.elim id s) (valuationSubringInProof.cjImpl f W) (valuationSubringInProof.natDegreeEqQ Z (valuationSubringInProof.cjImpl f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem polynomialBound_62 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (labelledTensor (valuationSubringInProof.cjImpl f W) id) ≤ eNNRealLeBall F w σ (labelledTensor W id) :=
  calc F.val (labelledTensor (valuationSubringInProof.cjImpl f W) id) = ∑ ω, w ω * F.val (labelledTensor (valuationSubringInProof.cjImpl f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (polynomialBound_45 F f W (σ                               ω)) (hw ω)

def expPolynomial_2 (w : Ω → ℝ) (G : ℝ) : Set (MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (eNNRealLeBall F w σ (labelledTensor b.1.f id) / G) ≤ b.2)}

theorem expExpPolynomial [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    PosMatrixSubData (F.expInProof_40 id G) (expPolynomial_2 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (eNNRealLeBall F w σ (labelledTensor (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [valueEqZero_305, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (eNNRealLeBall F w σ (labelledTensor (tensorKroneckerProduct b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [polynomialIdentity_32 F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold TensorValuation.expInProof_40
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [valuationSubringInProof.cjImpl, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (polynomialBound_62 F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem logIdentity_77 {G : ℝ} (hG : 0 < G) (x : LabelledTensor P) :
    G * Real.log (F.expInProof_40 id G (MulUnusedSectionVarsTheory.matrixInProof_26 (push x.y x.T))) = F.val x := by
  have hx : F.val (labelledTensor (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold TensorValuation.expInProof_40
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem comapSubmoduleIdentity_20 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.valueNonneg_17 (id : P → P)]
  obtain ⟨φ, hφ, hu, canonicalHeights_8⟩ := (expExpPolynomial F σ hw hw1 hs).existsExpMatrix (F.expInProof_38 id (by linarith) hs)
  obtain ⟨G, hG⟩ := TensorValuation.logIdentity_8 hφ
  refine ⟨G.evalIff _ hs.le, TensorValuation.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← logIdentity_77 F hs x, ← canonicalHeights_8]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (labelledTensor T x.y)) hT).trans (G.zero _)
      rw [TensorValuation.evalIffEqMul_2, this, mul_zero]
      exact valueNonneg_114 F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hT x.y)
      have hle := hu (MulUnusedSectionVarsTheory.matrixInProof_26 (push x.y x.T), Real.exp (eNNRealLeBall F w σ (labelledTensor (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [TensorValuation.evalIffEqMul_2, hG, ← le_div_iff₀' hs, ← polynomialIdentity_20,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.logBound_2 _ t ht))]
      exact hle

end finite

structure ComapComapSubmoduleInlToRightData (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : TensorValuation Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.comapSubmodule f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : TensorValuation P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧ G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x

theorem ComapComapSubmoduleInlToRightData.zMemRange [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : ComapComapSubmoduleInlToRightData w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧
      (∀ x : LabelledTensor P, (∀ v, .inl (x.y v) ∈ s) → (G.comapSubmodule Sum.inl).val x = F.val x) ∧
      ∀ x : LabelledTensor (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ eNNRealLeBall F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.comapSubmodule ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.comapSubmodule τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.comapSubmodule τ).comapSubmodule Sum.inl).val x = (G.comapSubmodule Sum.inl).val (labelledTensor x.T (ρ ∘ x.y)) := rfl
      _ = F.val (labelledTensor x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (labelledTensor x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have hvImpl := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at hvImpl
      · exact hρ p hvImpl
      · simp [ι, τ, hvImpl]
    exact congrArg (fun y => w ω * F.val (labelledTensor x.T y)) e

theorem sMembership_22 {Q : Type} (x : LabelledTensor Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem ComapComapSubmoduleInlToRightData.comapSubmoduleIdentity_7 [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : ComapComapSubmoduleInlToRightData w 𝒞) (hmem : 𝒞 F) :
    ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.distLeAdd O) → G.distLeAdd O) ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  classical
  choose H hH hF hle using h𝒞.zMemRange F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have logHeightLeFinrank : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ eNNRealLeBall F w σ x := fun x =>
    ((sMembership_22 x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, hmodImpl⟩ := TensorValuation.existsTendstoFilter 𝒰 H fun p q => ⟨_, (logHeightLeFinrank _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => hmodImpl O (.of_forall fun s => h _ (hH s)), TensorValuation.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (logHeightLeFinrank x)⟩
  refine tendsto_nhds_unique (hG (labelledTensor x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((sMembership_22 (labelledTensor x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem comapSubmoduleIdentity_44 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x :=
  have all : ComapComapSubmoduleInlToRightData w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (comapSubmoduleIdentity_20 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.comapSubmoduleIdentity_7 F σ trivial).imp fun _ h => h.2

theorem comapSubmoduleIdentity_33 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : TensorValuation (P ⊕ Z), (∀ O, F.distLeAdd O → G.distLeAdd O) ∧
    G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | ⟨⟨dimInProof_29⟩⟩
  · simp at hw1
  refine ⟨F.comapSubmodule (Sum.elim id (σ dimInProof_29)), fun O h => TensorValuation.distLeAdd.comapSubmodule h _, TensorValuation.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (TensorValuation.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (labelledTensor x.T y)) (Subsingleton.elim ..)

theorem comapSubmoduleIdentity_32 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x :=
  (comapSubmoduleIdentity_33 F σ hw1).imp fun _ h => h.2

end ArithmeticProofFramework.SpaceAnalyticAtCondition
