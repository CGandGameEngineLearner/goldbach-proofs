module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma flatGt {D i u m : ℕ} {p : AddMonoidAlgebraData} {X X' A : Type} [Fintype A] {f : X → submoduleInProof_3} {f' : X → A → submoduleInProof_3}
    {n : X → A → Bool → ℕ} (h : FilterExpCondition_2 D i p u m f f' n) (r : X' → X) :
    FilterExpCondition_2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma leTransAddLeAddLeft {p : AddMonoidAlgebraData} {h u u' σ : ℕ} (H : p.SignIdentityWittVectorCondition h u σ) (e : u' ≤ u) : p.SignIdentityWittVectorCondition h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma cardIdentity_53 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def FlatCondition {ValuationSubringValuationCondition A : Type} [Fintype ValuationSubringValuationCondition] (n : A → Bool → ℕ) (σ : ℕ) (a : ValuationSubringValuationCondition → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma frameInProof_57 {frameInProof : Frame} {h i c u m m' σ : ℕ} {p : AddMonoidAlgebraData} {Z AddSubgroupMatrixWIdentityData ValuationSubringValuationCondition X A₁ A₂ : Type} [Fintype Z] [Fintype AddSubgroupMatrixWIdentityData]
    [Fintype ValuationSubringValuationCondition] [Fintype A₁] [Fintype A₂] {f : X → submoduleInProof_3} {F₁ : X → A₁ → submoduleInProof_3} {G : X × A₁ → A₂ → submoduleInProof_3}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : FilterExpCondition_2 frameInProof.D i p u m f F₁ fun _ => n₁)
    (E₂ : FilterExpCondition_2 frameInProof.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : frameInProof.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card ValuationSubringValuationCondition * (m' + m + u * (p.m + 2)) + frameInProof.s ≤ h)
    (hp : p.SignIdentityWittVectorCondition h (card ValuationSubringValuationCondition * u) σ) (ρ : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData → ValuationSubringValuationCondition → X) :
    SubmoduleSpanCondition_3 frameInProof h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : ValuationSubringValuationCondition → A₁, ∑ y₂ : ValuationSubringValuationCondition → A₂,
      adjoinEqTop (FlatCondition n₁ σ y₁ ∧ FlatCondition n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card ValuationSubringValuationCondition * m' + card ValuationSubringValuationCondition * m) + card ValuationSubringValuationCondition * u * (p.m + 2) + frameInProof.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have hcoordEach : frameInProof.Flat i (i + 1) h := hF.intermediateFieldGt le_rfl (by omega) (by omega)
  have NumberFieldLamCondition : frameInProof.Flat (i + 1) (i + 1 + 1) h := hF.intermediateFieldGt (by omega) (by omega) le_rfl
  have R₁ := (FilterExpCondition_2.inlMemInr fun t : ValuationSubringValuationCondition => flatGt E₁ fun x => ρ x t).rw (h := h) (c := c) hcoordEach (by omega) hp
  have hn : ∀ _ : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData, ∑ y₁ : ValuationSubringValuationCondition → A₁, idealEqLog frameInProof.D (adjoinEqTop (FlatCondition n₁ σ y₁)) ≤ 2 ^ (card ValuationSubringValuationCondition * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => oneBound_3 _).trans ?_
    rw [card_univ, cardIdentity_53, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((FilterExpCondition_2.inlMemInr fun t : ValuationSubringValuationCondition => flatGt E₂ fun x : ValuationSubringValuationCondition → X × A₁ => x t).comapAlgebraMap
    (fun _ y₁ => adjoinEqTop (FlatCondition n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) hn).rw
    (h := h) (c := c) NumberFieldLamCondition hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, mulIdentity_11, and_comm]
  rfl

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
