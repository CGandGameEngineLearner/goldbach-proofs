module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem FiniteMassSubmoduleSystem
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem algebraMapEqZero_2 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def TendstoHeightPushCondition (M : SubmoduleSystem.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), SubmoduleSystemBasisSubmoduleRetData b S X

theorem SubmoduleSystemBasisSubmoduleRetData.ofBasisInProof {M : SubmoduleSystem.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    TendstoHeightPushCondition M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : FiniteMassSubmoduleSystem.{u} K} [Fintype ι] [Fintype κ]

theorem cardPos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem surjectiveEqRel (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), SubmoduleSystemBasisSubmoduleRetData b S X → rank X = Fintype.card n * r := by
  by_cases hS : TendstoHeightPushCondition M.toSubmoduleSystem S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.ofBasisInProof).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨rank (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.someInjectiveHcEq k
  have := cardPos b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (cardPos c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def lengthInProof (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (surjectiveEqRel S).choose

theorem SubmoduleSystemBasisSubmoduleRetData.relIdentity_11 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    rank X = Fintype.card n * lengthInProof S := (surjectiveEqRel S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem polynomialNeNum {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : TendstoHeightPushCondition M.toSubmoduleSystem S) (hT : TendstoHeightPushCondition M.toSubmoduleSystem T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      SubmoduleSystemBasisSubmoduleRetData b S X ∧ SubmoduleSystemBasisSubmoduleRetData b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := algebraMapEqZero_2 t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem finBasisIntermediateField_2 {M : SubmoduleSystem.{u} K} (A : M.Sub ι) : TendstoHeightPushCondition M (toAffinePoint K' A.1) :=
  (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (Module.finBasis K (⊥ : IntermediateField K K')) A).ofBasisInProof

theorem botMemFinBasisGt (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleBotMemInfMemBotMemData K' (K' ⊗[K] M.W) fun _ => {S | TendstoHeightPushCondition M.toSubmoduleSystem S} where
  bot_mem _ _ := (SubmoduleSystemBasisSubmoduleRetData.numberFieldEqOne (Module.finBasis K (⊥ : IntermediateField K K'))).ofBasisInProof
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomialNeNum hA hB 0
    exact (hX.degreeOfLeN hY).ofBasisInProof
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomialNeNum hA hB 0
    exact (hX.submoduleEqTop hY).ofBasisInProof
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := polynomialNeNum hA (finBasisIntermediateField_2 ⊥) t
    exact (hX.map s).ofBasisInProof
  aMemComap t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := polynomialNeNum (finBasisIntermediateField_2 ⊥) hB t
    exact (hY.comapSubmodule s).ofBasisInProof

variable (K') in
def submoduleSystem_20 (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleSystem.{u} K' := SubmoduleSystem.subringLinearMap (K' ⊗[K] M.W) (fun _ => {S | TendstoHeightPushCondition M.toSubmoduleSystem S}) (botMemFinBasisGt M)

theorem relIdentityLeOfMulLeMulLeft {S T : (submoduleSystem_20 K' M).Sub ι} (h : S ≤ T) : lengthInProof (M := M) S.1 ≤ lengthInProof (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomialNeNum S.2 T.2 0
  have := powLePowLeftSuccLeSuccLe ((hX.valuationIffComap hY).1 h)
  rw [hX.relIdentity_11, hY.relIdentity_11] at this
  exact le_of_mul_le_mul_left this (cardPos b)

theorem comapSubmoduleENNReal (t : Matrix κ ι K') (S : (submoduleSystem_20 K' M).Sub ι) (T : (submoduleSystem_20 K' M).Sub κ) :
    lengthInProof (M := M) (S.map t ⊔ T).1 - lengthInProof (M := M) T.1 = lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T.comap t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := polynomialNeNum S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (matrixInProof_179 b s) X Y)
  rw [relEqSub le_sup_right, ← M.rel_inf, relEqSub inf_le_left, ((hX.map s).submoduleEqTop hY).relIdentity_11,
    (hX.degreeOfLeN (hY.comapSubmodule s)).relIdentity_11, hX.relIdentity_11, hY.relIdentity_11, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (cardPos b).ne' e

theorem submoduleSystemGtENNReal (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_20 K' M)
    fun S T => ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T).1) where
  relEqZero h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  hRelIdentity A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (relIdentityLeOfMulLeMulLeft h')) (sub_nonneg.2 (relIdentityLeOfMulLeMulLeft h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, comapSubmoduleENNReal]

variable (K') in
def submoduleSystemENNReal (M : FiniteMassSubmoduleSystem.{u} K) : MeasuredSubmoduleSystem.{u} K' :=
  MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_20 K' M) (fun S T => ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T).1)) (submoduleSystemGtENNReal M)

variable (K') in
def boundedLatticeHomSub_4 (M : FiniteMassSubmoduleSystem.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) where
  toFun A := ⟨toAffinePoint K' A.1, finBasisIntermediateField_2 A⟩
  map_sup' A B := Subtype.ext (subEq_2 A B)
  map_inf' A B := Subtype.ext (submoduleForallAndEq A B)
  map_top' := Subtype.ext (subEqTop_16 (M := M.toSubmoduleSystem))
  map_bot' := Subtype.ext (subEqBot_15 (M := M.toSubmoduleSystem))

theorem algebraMapIdentity_119 (t : Matrix κ ι K) (A : M.Sub ι) :
    boundedLatticeHomSub_4 K' M κ (A.map t) = (boundedLatticeHomSub_4 K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (arithmeticActionIdentity_57 t A)

theorem comapSubmoduleIdentity_39 (t : Matrix κ ι K) (B : M.Sub κ) :
    boundedLatticeHomSub_4 K' M ι (B.comap t) = (boundedLatticeHomSub_4 K' M κ B).comap (t.map (algebraMap K K')) := Subtype.ext (comapSubmoduleEqComap_2 t B)

theorem cardIdentity_87 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S.1 X) :
    Fintype.card n * ((submoduleSystemENNReal K' M).rel S ⊥).toReal = rank X := by
  have h₀ : lengthInProof (M := M) (⊥ : (submoduleSystem_20 K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((SubmoduleSystemBasisSubmoduleRetData.numberFieldEqOne b).relIdentity_11.symm.trans FiniteMassSubmoduleSystem.rank_bot)).resolve_left (cardPos b).ne'
  have h₁ : lengthInProof (M := M) (⊥ : (submoduleSystem_20 K' M).Sub ι).1 ≤ lengthInProof (M := M) S.1 := relIdentityLeOfMulLeMulLeft (bot_le (a := S))
  rw [h.relIdentity_11]
  change _ * (ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem cardIdentity_51 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((submoduleSystemENNReal K' M).rel ((boundedLatticeHomSub_4 K' M ι A).map (t.map F.val)) ⊥).toReal =
      rank (M := M) ((Sub.pi fun _ : n => A).map (matrixInProof_179 b t)) := cardIdentity_87 ((SubmoduleSystemBasisSubmoduleRetData.toAffinePoint b A).map t)

theorem relIdentity_50 (A : M.Sub ι) : ((submoduleSystemENNReal K' M).rel (boundedLatticeHomSub_4 K' M ι A) ⊥).toReal = rank A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (cardPos b).ne' ?_
  rw [cardIdentity_87 (S := boundedLatticeHomSub_4 K' M ι A) (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint b A), submoduleSystemEqSum]
  simp

theorem sIdentity_24 (S : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (boundedLatticeHomSub_4 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.uEqSubmodule⟩

theorem relDistinct (S T : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) : (submoduleSystemENNReal K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end ArithmeticProofFramework.BasisTensorProductTheory
