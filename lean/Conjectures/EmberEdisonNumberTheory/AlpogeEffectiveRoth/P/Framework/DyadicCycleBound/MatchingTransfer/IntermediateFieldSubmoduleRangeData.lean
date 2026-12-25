module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J submoduleSubmonoidEnd T T' : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : matrixAddSubgroup x w} (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w) (e : (Option (dEqAdd x) ⊕ intermediateFieldInProof_6 x) ⊕ T ↪ T')

def RangeRenamingElimCondition_2 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F), rangeRenaming (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def subalgebraIdentity_2 (m : J → intermediateFieldMatrix x → F) (θ : J → dEqAdd x × Fin w → F) (σ : J × submoduleInProof_7 x w → F) (f : Bool × dualNumber J x → F) : submoduleMatrix_10 J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def mvPolynomialMvPolynomial_2 (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) (f : Bool × dualNumber J x → F) : submoduleMatrix_4 J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sumEqSubalgebraIdentity (G : (submoduleMatrix_10 J x w → F) → submoduleInProof_3) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (subalgebraIdentity_2 m θ σ f) := by
  rw [sumEqElim]
  refine (sumIdentity_10 fun v : J → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [elimGt_4, elimGt_4]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sumIdentity_10 fun σ : J → submoduleInProof_7 x w → F => ∑ θ, ∑ f, G (subalgebraIdentity_2 m θ (fun q => σ q.1 q.2) f)).symm
lemma sumIdentity_336 (G : (submoduleMatrix_4 J T x w → F) → submoduleInProof_3) : ∑ a, G a = ∑ Y, ∑ f, G (mvPolynomialMvPolynomial_2 Y f) := by
  rw [sumEqElim]
  exact sumIdentity_10 fun Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F => ∑ f, G (mvPolynomialMvPolynomial_2 Y f)

lemma inlEqMonomial (h1 : ElimCondition A) (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) : pImpl A IsOpenIsConnectedCondition z * PrImpl (rangeInclusion etaleLam em e z) =
    adjoinEqTop ((fun q => z (.inr (.inr q))) = existsNumberField_2 fun κ k => z (.inr (.inl (κ, k)))) *
    (submoduleInProof_165 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (adjoinEqTop (rangeRenaming (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (fderivIdentityInl (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      polynomialInProof_2 A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        PrImpl fun k => z (.inr (.inl (κ, k))))) := by
  rw [pImpl, rangeInclusionEqEtaleLam, mul_assoc, mul_assoc, etaleLamEqRangeRenaming IsOpenIsConnectedCondition etaleLam em h1]

structure IntermediateFieldSubmoduleRangeData (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (m : J → intermediateFieldMatrix x → F) (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) (f₁ f₂ : Bool × dualNumber J x → F) :
    Prop where
  vandermondeEqProd : rangeRenaming c
  ok : ∀ j, ActInrCondition (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (fderivIdentityInl c j)
  one : f₁ = filterIdentity_4 c m
  two : f₂ = existsNumberField_2 Y
  tr : ∃ σ, ∀ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c m σ κ (Y κ) * PrImpl (Y κ) ≠ 0

lemma inlGtInr_2 (h1 : ElimCondition A) {z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F} (h : pImpl A IsOpenIsConnectedCondition z * PrImpl (rangeInclusion etaleLam em e z) ≠ 0) :
    IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [inlEqMonomial IsOpenIsConnectedCondition etaleLam em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(prodIdentityIndep c).1, fun j => (valueEqZero_219 h1 d j).1, fun j => funext fun k => congrFun ((prodIdentityIndep c).2 j) (.inl k),
    prodIdentityIndep b, prodIdentityIndep a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma IntermediateFieldSubmoduleRangeData.twoFderivIdentityEq (h4 : RangeRenamingElimCondition_2 IsOpenIsConnectedCondition) {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {m : J → intermediateFieldMatrix x → F} {Y Y' : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F}
    {f₁ f₂} (h : IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition c m Y f₁ f₂) {σ} (h' : ∀ κ, CompValTheory.algebraicIndependentEqZero IsOpenIsConnectedCondition c m σ κ (Y' κ) * PrImpl (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = existsNumberField_2 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (iffRangeRenamingMatrix (L := Unit) (fderivIdentity_4 c h.vandermondeEqProd) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma elimEqInl_4 (h1 : ElimCondition A) (h4 : RangeRenamingElimCondition_2 IsOpenIsConnectedCondition) {z₀ : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F} (h : pImpl A IsOpenIsConnectedCondition z₀ * PrImpl (rangeInclusion etaleLam em e z₀) ≠ 0)
    (z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F) :
    ∑ a₁, ∑ a₂, adjoinEqTop ((fun q => Sum.elim (Sum.elim z a₁) a₂ (matrixAddSubgroup_2 q)) = fun q => z₀ (matrixAddSubgroup_2 q)) *
      (pImpl A IsOpenIsConnectedCondition (Sum.elim (Sum.elim z a₁) a₂) * PrImpl (rangeInclusion etaleLam em e (Sum.elim (Sum.elim z a₁) a₂))) =
    adjoinEqTop ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A IsOpenIsConnectedCondition (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := inlGtInr_2 IsOpenIsConnectedCondition etaleLam em e h1 h
  have nm : ∀ m θ σ f₁ (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (subalgebraIdentity_2 m θ σ f₁)) (mvPolynomialMvPolynomial_2 Y f₂) (matrixAddSubgroup_2 q)) = fun q => z₀ (matrixAddSubgroup_2 q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × intermediateFieldMatrix x), Sum.forall (α := J × _), Sum.forall (α := intermediateFieldInProof_6 x × _),
      Sum.forall (α := Bool × dualNumber J x), Prod.forall (α := J), Prod.forall (α := intermediateFieldInProof_6 x), matrixAddSubgroup_2, subalgebraIdentity_2, mvPolynomialMvPolynomial_2, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sumEqSubalgebraIdentity, sumIdentity_336, nm]
  simp only [inlEqMonomial IsOpenIsConnectedCondition etaleLam em e h1, Sum.elim_inl, Sum.elim_inr, subalgebraIdentity_2, mvPolynomialMvPolynomial_2, submoduleInProof_165]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, valueEqZero_75, zero_mul, sum_const_zero]
  simp only [hc, ← mulIdentity_11, mul_assoc, ← mul_sum, sumIdentity_4, oneIdentity_4, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sumIdentity_8, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (fderivIdentityInl c j)) (θ (fderivIdentityInl c j))) ↔ ∀ j, θ j = θ (fderivIdentityInl c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => adjoinEqTop _), prodIdentity, oneIdentity_2 L.one, oneIdentity_2 L.vandermondeEqProd, propextExactsEq e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [valueEqZero_9 a, zero_mul, mul_zero]
  by_cases n : ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c m (fun j k => σ (j, k)) κ (Y κ) * PrImpl (Y κ) = 0
  · simp only [n, mul_zero]
  rw [oneIdentity_2 (L.twoFderivIdentityEq IsOpenIsConnectedCondition h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma elimGt_20 (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : CutOutInWeightElimCondition A) (h3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition γ) (h4 : RangeRenamingElimCondition_2 IsOpenIsConnectedCondition) (ν : matrixInProof_2 J submoduleSubmonoidEnd x → F)
    (h : Bool) : CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × addSubgroupInProof x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, mvPolynomialInProof_4 x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F => ∑ a₁, ∑ a₂, adjoinEqTop ((fun q => Sum.elim (Sum.elim z a₁) a₂ (matrixAddSubgroup_2 q)) = ν) *
        (pImpl A IsOpenIsConnectedCondition (Sum.elim (Sum.elim z a₁) a₂) * PrImpl (rangeInclusion etaleLam em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F, (fun q => z₀ (matrixAddSubgroup_2 q)) = ν ∧ pImpl A IsOpenIsConnectedCondition z₀ * PrImpl (rangeInclusion etaleLam em e z₀) ≠ 0
  swap
  · refine CutOutInWeightImpl.aevalIff.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, prodIdentityIndep (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := inlGtInr_2 IsOpenIsConnectedCondition etaleLam em e h1 n
  have loc : CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × addSubgroupInProof x w => q.1 == h) 0 fun z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F =>
      adjoinEqTop ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutOutInWeightImpl.detLog false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (cutOutInWeightEqCard h0 h2 h3 L.vandermondeEqProd L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (elimEqInl_4 IsOpenIsConnectedCondition etaleLam em e h1 h4 n)

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
