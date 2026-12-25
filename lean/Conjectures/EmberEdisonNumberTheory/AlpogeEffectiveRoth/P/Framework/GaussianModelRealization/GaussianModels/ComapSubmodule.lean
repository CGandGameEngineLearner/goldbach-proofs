module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.CardEqLinearMap

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub PreorderSubMonotoneTagData

variable {C R : Type} {r r' : CardMonoCondition C R} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def ReadCondition (k₀ : Tag R) (W : SubReadSurjReadData ρ.M A B) (W' : SubReadSurjReadData ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem lowIdentity_4 (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (lowBound ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : SubReadSurjReadData ρ.M A B} {W' : SubReadSurjReadData ρ'.M A' B'}

namespace ReadCondition

theorem relIdentity_11 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  rw [W.relIdentity_15 ι _ _ h₁ h₂ h₃ h₄, W'.relIdentity_15 ι _ _ h₁' h₂' h₃' hPowDvdAdd,
    SubInfinitePlaceBasicTagCases.idealIdentity_5 (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem submoduleEqTop {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') : ReadCondition k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.hTBound ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' hPowDvdAdd, W'.hTBound ι _ _ h₁' h₂' h₃' hPowDvdAdd⟩

theorem degreeOfLeN {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') : ReadCondition k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.readIdentity ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.readIdentity ι _ _ h₁' h₂' h₃' hPowDvdAdd⟩
end ReadCondition

structure SrcSubMembershipConstSrcData (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace SrcSubMembershipConstSrcData
variable {c₀ : Tag C} (L : SrcSubMembershipConstSrcData c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : ReadCondition k₀ W W' ι S S') : ReadCondition k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [lowIdentity_4, lowIdentity_4, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((monoIdentity t h₂).trans (arithmeticActionSumMemLe t A)) (spanBound_2 L.le),
    W.matrixSub_6 t X h₁ h₂⟩, le_sup_right, sup_le ((monoIdentity t h₂').trans (arithmeticActionSumMemLe t A')) (spanBound_2 L.le'),
    W'.matrixSub_6 t X' h₁' h₂'⟩

theorem readCondition_9 : ReadCondition k₀ W W' Unit ⊤ ⊤ := by
  have hc := SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : CardMonoCondition C R} (σ : PreorderSubMonotoneTagData s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [topIdentity_7, inf_top_eq, SubmoduleSystem.Sub.matrixEqS, lowIdentity_4, nIdentity, e, matrixIdentity_65, matrixIdentity_109] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(nIdentity B).le.trans L.le, (nIdentity A).ge, (congrArg _ (nIdentity A).symm).trans (W.hReadEqTop _)⟩,
    (nIdentity B').le.trans L.le', (nIdentity A').ge, (congrArg _ (nIdentity A').symm).trans (W'.hReadEqTop _)⟩

theorem numberFieldEqOne (ι : Type) [Fintype ι] : ReadCondition k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.readCondition_9
  have e : ∀ (M : SubmoduleSystem.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (comapSubmoduleIff_3.2 (comapSubmoduleEqTop _).ge)
  rwa [e, e] at h

theorem readConditionSup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, ReadCondition k₀ W W' ι (S j) (S' j)) : ReadCondition k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.numberFieldEqOne ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).submoduleEqTop ih

theorem detNeZero_2 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, ReadCondition k₀ W W' Unit (U i) (U' i)) : ReadCondition k₀ W W' μ (detNeZero_2 q U) (detNeZero_2 q U') :=
  L.readConditionSup univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : ReadCondition k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.detNeZero_2 (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.readCondition_9
  rwa [matrixIdentity_65, matrixIdentity_65, matrixIdentity_109, matrixIdentity_109, subEqTop_3, subEqTop_3] at h

theorem comapSubmodule (t : Matrix κ ι ℚ) {T T'} (h : ReadCondition k₀ W W' κ T T') : ReadCondition k₀ W W' ι (T.comap t) (T'.comap t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.relIdentity_15 ι _ _ (spanBound_2 L.le) le_rfl h₁ h₂, e]; exact W.N.rel_eq_zero_of_le le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.relIdentity_15 ι _ _ (spanBound_2 L.le') le_rfl h₁' h₂', e']; exact W'.N.rel_eq_zero_of_le le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (comapSubmoduleIff_3.1 ((arithmeticActionSumMemLe t B).trans h₃)), inf_le_left, W.matrixSub_8 t Y h₃ h₄⟩,
    le_inf h₁' (comapSubmoduleIff_3.1 ((arithmeticActionSumMemLe t B').trans h₃')), inf_le_left, W'.matrixSub_8 t Y' h₃' hPowDvdAdd⟩

theorem readConditionInf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, ReadCondition k₀ W W' ι (S j) (S' j)) : ReadCondition k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).degreeOfLeN ih

theorem mvPolynomialIffEval (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, ReadCondition k₀ W W' Unit (K k) (K' k)) : ReadCondition k₀ W W' μ (mvPolynomialIffEval p K) (mvPolynomialIffEval p K') :=
  L.readConditionInf univ fun k => L.comapSubmodule _ (h k)

theorem singleIdentity_2 {S S' T T'} (hS : ReadCondition k₀ W W' ι S S') (hT : ReadCondition k₀ W W' κ T T') :
    ReadCondition k₀ W W' (ι × κ) (S.rectProd T) (S'.rectProd T') := by
  rw [singleIdentityIdentity_2, singleIdentityIdentity_2]
  exact (L.readConditionInf univ fun _ => L.comapSubmodule _ hS).degreeOfLeN (L.readConditionInf univ fun _ => L.comapSubmodule _ hT)

theorem relIdentity_11 {S S'} (h : ReadCondition k₀ W W' ι S S') : FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank S' := by
  rw [FiniteMassSubmoduleSystem.rank, FiniteMassSubmoduleSystem.rank, h.relIdentity_11 L.hN (L.numberFieldEqOne ι)]

theorem logEqExp {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', ReadCondition k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : SubSumMatrixCases 𝒰 ι S) :
    ∃ S', ReadCondition k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = FlatRealization.detNeZero_2 q U') ∨ ∃ p, S' = FlatRealization.mvPolynomialIffEval p U') := by
  obtain ⟨κ, _, U, hU, hform⟩ := subEqBot_16 hS
  have : ∀ k, ∃ U', ReadCondition k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.readCondition_9, ht⟩
    · exact ⟨⊥, h ▸ L.numberFieldEqOne Unit, hb⟩
  choose U' hU' hQ using this
  rcases hform with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.detNeZero_2 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.mvPolynomialIffEval p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end SrcSubMembershipConstSrcData

theorem leSupRightLeRflLe (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b ∧ ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.isGLBEqMul k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.isGLBEqMul k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem SrcSubMembershipConstSrcData.aevalEqRange {γ : ℝ → C} {c : ℝ} (L : SrcSubMembershipConstSrcData ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    ReadCondition k₀ W W' Unit (W.read Unit (ρ.aevalEqRange k₀ γ c b)) (W'.read Unit (ρ'.aevalEqRange k₀ γ c b)) := by
  refine ⟨_, _, ρ.readGt ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [nIdentity]
  · rw [L.hB]; exact (leSupRightLeRflLe ρ k₀ γ c b).1
  · rw [L.hA]; exact (leSupRightLeRflLe ρ k₀ γ c b).2
  · rw [L.hB']; exact (leSupRightLeRflLe ρ' k₀ γ c b).1
  · rw [L.hA']; exact (leSupRightLeRflLe ρ' k₀ γ c b).2

end ArithmeticProofFramework.FlatRealization.TagReadTheory
