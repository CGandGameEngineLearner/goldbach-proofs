module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
open RadialMetricAction IsCompleteCAT0

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem dependsOnGt (f : Γ → Δ) (Z : MixedSampleSpace → Γ) : IsDeterminedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := fun _ _ e => congrArg Prod.fst e
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem equivOfBijective {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ} (hf : Function.Bijective f) : IsUniformLocal (f ∘ E) :=
  h.comp (uniqueApplySymmApply (Equiv.ofBijective f hf))
theorem indHf {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : SubmoduleCondition_3 f) (hf' : SubmoduleCondition_3 f') : IsUniformLocal (pairVariables (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  indepIff.2 ⟨u.comp hf, u'.comp hf', ind.mono (dependsOnGt f E) (dependsOnGt f' E')⟩
theorem addGt_2 [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  let ⟨v, algebraicIndependentNeZero⟩ := ind.mvPolynomialDvdAeval u fun c => Equiv.addRight c
  indepIff.2 ⟨v, u', algebraicIndependentNeZero⟩
theorem existsIndRangeIdentity {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : ∃ B : FamElimInrDepNilData, B.Is E :=
  let ⟨_, _, ind⟩ := isRatLeSqrt Unit h.1
  (h.rangeIdentity ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def zMod_30 (s : Finset ℕ) {q : ℕ} (E : MixedSampleSpace → ZMod q) : MixedSampleSpace → s → ZMod p := fun ω i => digitAt p i (E ω)

theorem xEqY_10 {x y : ZMod (p ^ j)} (h : ∀ i < j, digitAt p i x = digitAt p i y) : x = y :=
  (bijectiveGtZMod j).1 (funext fun i => h i i.2)
theorem polynomialIdentityIffZMod {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    lowDigits p i x = lowDigits p i y ↔ ∀ l < i, digitAt p l x = digitAt p l y :=
  ⟨fun e l hl => by rw [← zModIdentity_7 hl hi, e, zModIdentity_7 hl hi],
    fun e => xEqY_10 fun l hl => by rw [zModIdentity_7 hl hi, zModIdentity_7 hl hi, e l hl]⟩
theorem zModIdentity_163 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → digitAt p l x = digitAt p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), digitAt p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [digitAt, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (xEqY_10 fun l hl => ?_)
    rw [digitAt, digitAt, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem polynomialIdentityIdentity_8 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    lowDigits p j (down p n x) = down p j (lowDigits p (j + 1) x) := xEqY_10 fun i hi => by
  rw [zModIdentity_7 hi h, zModIdentity_27, zModIdentity_27, zModIdentity_7 (by omega) (by omega)]

variable {E : MixedSampleSpace → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem zModIdentity_40 {Γ : Type} {Z : MixedSampleSpace → Γ} : IsDeterminedBy (zMod_30 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, digitAt p i (E ω) = digitAt p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem zMod_46 {Γ : Type} {Z : MixedSampleSpace → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, digitAt p i (E ω) = digitAt p i (E ω')) → Z ω = Z ω') : IsDeterminedBy Z (zMod_30 p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem zMod_189 (h : s ⊆ t) : IsDeterminedBy (zMod_30 p s E) (zMod_30 p t E) :=
  zMod_46 fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem zMod_134 {i : ℕ} (h : i ∈ s) : IsDeterminedBy (digitAt p i ∘ E) (zMod_30 p s E) := zMod_46 fun _ _ e => e i h

theorem zModGt (hE : IsUniformLocal E) : IsUniformLocal fun ω (i : Fin j) => (digitAt p i ∘ E) ω := equivOfBijective hE (bijectiveGtZMod j)
theorem zMod_17 (hE : IsUniformLocal E) {i : ℕ} (hi : i < j) : IsUniformLocal (digitAt p i ∘ E) := hE.comp (zModZMod hi)
theorem zModRange (hE : IsUniformLocal E) (hs : s ⊆ Finset.range j) :
    IsUniformLocal (pairVariables (zMod_30 p s E) (zMod_30 p (Finset.range j \ s) E)) := by
  refine equivOfBijective hE (f := fun x => (fun i : s => digitAt p i x, fun i : ↥(Finset.range j \ s) => digitAt p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => xEqY_10 fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem indepZMod (hE : IsUniformLocal E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (zMod_30 p s E) (zMod_30 p t E) :=
  (indepIff.1 (zModRange hE hs)).2.2.mono (fun _ _ e => e) (zMod_189 (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem indepZMod_2 (hE : IsUniformLocal E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (digitAt p i ∘ E) (digitAt p l ∘ E) :=
  (indepZMod hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (zMod_134 (by simp))
    (zMod_134 (by simp))

variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem polynomialIdentityEqZMod_2 {i : ℕ} (hi : i ≤ j) : entropyFiltration W (lowDigits p i ∘ E) = entropyFiltration W (zMod_30 p (Finset.range i) E) :=
  leAntisymmSetoidBoundEq (zMod_46 fun _ _ e => (polynomialIdentityIffZMod hi).2 (by simpa using e))
    (zModIdentity_40.2 fun _ _ e => by simpa using (polynomialIdentityIffZMod hi).1 e)
theorem powEqZMod {i : ℕ} (hi : i ≤ j) :
    entropyFiltration W (fun ω => (E ω).val / p ^ i) = entropyFiltration W (zMod_30 p (Finset.range j \ Finset.range i) E) :=
  leAntisymmSetoidBoundEq (zMod_46 fun _ _ e => (zModIdentity_163 hi).2 fun l h h' => e l (by simp [h, h']))
    (zModIdentity_40.2 fun _ _ e l hl => (zModIdentity_163 hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem zModIdentity_75 (hE : IsUniformLocal E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    entropyFiltration W (zMod_30 p (insert a s) E) = entropyFiltration W (digitAt p a ∘ E) ⊞₂ entropyFiltration W (zMod_30 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (indepZMod hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (zMod_134 (i := a) (by simp))
    fun _ _ e => e
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep ind).1]
  refine leAntisymmSetoidBoundEq (zModIdentity_40.2 fun _ _ e i hi => ?_) (zMod_46 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem zModEqZero_4 : entropyFiltration W (zMod_30 p ∅ E) = 0 := by
  rw [← valueEqZero_20 (W := W) ()]
  exact leAntisymmSetoidBoundEq (zModIdentity_40.2 (by simp)) fun _ _ _ => rfl
theorem zModMembership_3 (hE : IsUniformLocal E) {𝒦 : Set W.M.F} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : entropyFiltration W (zMod_30 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact zModEqZero_4 (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [zModIdentity_75 hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem zModEqSpan_2 (hE : IsUniformLocal E) {𝒦 : Set W.M.F} (h : SmulBoxMatrixInfixlData 𝒦) (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : entropyFiltration W (zMod_30 p s E) = boxSum s fun i => entropyFiltration W (digitAt p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact zModEqZero_4.trans (spanEqZero _).symm
  | insert a s ha ih =>
    rw [zModIdentity_75 hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      spanIdentity_4 h ha fun i hi => hd i (by simpa using hs hi)]
theorem zModIdentity_38 : entropyFiltration W E = entropyFiltration W (zMod_30 p (Finset.range j) E) := by
  rw [← polynomialIdentityEqZMod_2 le_rfl]
  exact congrArg _ (funext fun ω => (polynomialIdentityEqX _).symm)
theorem existsZModRange (hE : IsUniformLocal E) {B : FamElimInrDepNilData} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.ArithmeticCondition B₁ B₂ ∧ B₁.Is (zMod_30 p s E) ∧ B₂.Is (zMod_30 p (Finset.range j \ s) E) := by
  refine FamElimInrDepNilData.fEqCoeff ?_ (zModRange hE hs)
  rw [FamElimInrDepNilData.Is, ← hB]
  refine le_antisymm (setoidBound_2 fun _ _ e => xEqY_10 fun i hi => ?_) (setoidBound_2 fun _ _ e =>
    Prod.ext (funext fun i => congrArg (digitAt p i) e) (funext fun i => congrArg (digitAt p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem zModStrictBound (hE : IsUniformLocal E) : ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := matrixConditionMembership (iffCardSubmoduleIndep.1 (zModGt hE)).2 (x := fun i : Fin j => entropyFiltration W (digitAt p i ∘ E))
    fun i => ⟨matrixCondition (zMod_17 hE i.2).1, submoduleMatrix_3 (zMod_17 hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem matrixConditionSubmoduleMatrix_4 (hE : IsUniformLocal E) {B : FamElimInrDepNilData} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = entropyFiltration W (zMod_30 p s E)) (hn' : n' = entropyFiltration W (zMod_30 p (Finset.range j \ s) E) ⊞₂ B.existsCharZeroIsAlgClosed W) :
    n ⊞₂ n' = 0 ∧ (IsPolarToInvariants n ∧ SubmoduleMatrixSubmoduleSize_2 n) ∧ (IsPolarToInvariants n' ∧ SubmoduleMatrixSubmoduleSize_2 n') ∧ (∀ i < j, ∀ y, IsFixedByStabilizer (digitAt p i ∘ E) y → IdealIndRenameBindData n n' y) ∧
      IdealIndRenameBindData n n' (B.existsCharZeroIsAlgClosed W) ∧ ∀ y, B.subalgebraMvPolynomial W y → IdealIndRenameBindData n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := existsZModRange hE hB hs
  obtain ⟨-, neg, hNegTopIdentity⟩ := split.topIdentity (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← hNegTopIdentity] at hn'
  subst hn hn'
  have hBoxIdentity : ∀ y : W.M.F, B₁.subringInProof_3 y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y := fun y hy =>
    (B₁.topInProof.sEqStep y).1 (FamElimInrDepNilData.topInProof_3 hy)
  have hTopIdentity_4 : ∀ y : W.M.F, B₁.subalgebraMvPolynomial W y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y := fun y hy =>
    (B₁.topInProof.sEqStep y).1 (FamElimInrDepNilData.lamInProof_4 hy)
  refine ⟨B₁.topInProof, ⟨B₁.topInProof_2.1, B₁.subringTop.1.monoSubsetUnionLeft⟩, ⟨B₁.topInProof_2.2, B₁.subringTop.2.monoSubsetUnionLeft⟩, fun i hi y hy => ?_, ?_,
    fun y hy => hTopIdentity_4 y (split.existsMvPolynomialAeval hy)⟩
  · by_cases h : i ∈ s
    · exact hBoxIdentity y ((hy.mono (zMod_134 h)).on h₁.ge)
    · exact hTopIdentity_4 y (split.subringIffSubmoduleMatrix ((hy.mono (zMod_134 (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact IdealIndRenameBindData.box B₁.topInProof (hBoxIdentity _ B₁.subringTop.2) (hTopIdentity_4 _ (split.subringIffSubmoduleMatrix B₂.subringTop.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (MixedSampleSpace → Γ) → W.M.F}
omit [W.IsDense] in
theorem actInProof_8 (h : Le x y) (hx : ∀ E, IsUniformLocal E → x E = x' E) (hy : ∀ E, IsUniformLocal E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := indepIff.1 hE
    rw [← hx _ (indepIff.1 (addGt_2 hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem actGt_4 (h : Le x y) {f : Δ → Γ} (hf : SubmoduleCondition_3 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (indHf hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem eqvTopGt (h : IsCenteredEquivariant x) {f : Δ → Γ} (hf : SubmoduleCondition_3 f) : IsCenteredEquivariant fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.isCentered _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem eqvHy (h : Le x y) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) : IndepDistCondition 0 x E id (y E) :=
  iffHEIndepIff.1 (valuationIffComap.1 h) E hE
theorem aLeExp (hx : IsCenteredEquivariant x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  valuationIffComap.2 (iffHEIndepIff.2 fun _ hE => (eqvHy h hE).box hx (hy.aevalEqU hE) (hy'.aevalEqU hE))
theorem addIdentity_163 (hx : Eqv x) (h : Le x (entropyFiltration W)) {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Θ} (hE : IsUniformLocal E) (hi : Indep E Z) (κ : Θ → Γ) :
    entropyFiltration W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = entropyFiltration W Z ⊞₂ x E := by
  have := addIdentity_10 hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, boxMidIdentityEq, boxMidIdentityEq (x E)] at this
end Order

end ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
