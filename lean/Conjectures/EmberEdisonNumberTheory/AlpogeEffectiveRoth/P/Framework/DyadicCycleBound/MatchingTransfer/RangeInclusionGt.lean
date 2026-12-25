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

variable {x w D i s s' : ℕ} {J submoduleSubmonoidEnd T T' ι : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : matrixAddSubgroup x w} {IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w} (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w) (e : (Option (dEqAdd x) ⊕ intermediateFieldInProof_6 x) ⊕ T ↪ T')

lemma submoduleGt_85 (r : Bool × addSubgroupInProof x w → ι) : submoduleInProof_14 (x * w) fun z : ι → F => submoduleInProof_94 fun q => z (r q) := by
  simpa [submoduleInProof_94] using submoduleGt fun k : addSubgroupInProof x w => submoduleGt_2 (.existsArithmeticAbelianHeights (r (false, k))) (.existsArithmeticAbelianHeights (r (true, k))) (.existsArithmeticAbelianHeights (r (true, k)))
    fun a b _ => a = b

lemma submoduleCard_16 (hA : ∀ b, submoduleInProof_14 s (A b)) (c : Bool ⊕ submoduleSubmonoidEnd → ι) (u : matrixInProof_45 x w → ι) (σ : submoduleInProof_7 x w → ι) (y : addSubgroupInProof x w → ι)
    (t : Bool × addSubgroupInProof x w → ι) : submoduleInProof_14 (200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w))) fun z : ι → F =>
      existsMatrixTrace A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, submoduleInProof_14 s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .existsArithmeticAbelianHeights _)
  exact submoduleInProof_27 (submoduleIdentity_8 (.existsArithmeticAbelianHeights _) (submoduleIdentity_8 (.existsArithmeticAbelianHeights _) (a _) ((a _).mul (submoduleGt_85 t)))
    ((submoduleGt_3 (submoduleGt_8 (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _) (submoduleGt_8 (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _)).mul (submoduleGt_85 t)))
    (by omega)

lemma submoduleGt_92 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    submoduleInProof_14 (card Q) fun z => adjoinEqTop ((fun q => z (f q)) = g z) := by
  refine (submoduleGt (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => propextExactsEq funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [submoduleGt_2 (.existsArithmeticAbelianHeights (f q)) (.existsArithmeticAbelianHeights (f q)) (.existsArithmeticAbelianHeights (f q)) fun a _ _ => a = 0,
    submoduleGt_2 (.existsArithmeticAbelianHeights (f q)) (.existsArithmeticAbelianHeights a) (.existsArithmeticAbelianHeights b) fun a b c => a = b * c]

lemma submoduleCard_9 (hA : ∀ b, submoduleInProof_14 s (A b)) (hL : ∀ κ, submoduleInProof_14 s' (IsOpenIsConnectedCondition κ)) :
    submoduleInProof_14 (card (Bool × dualNumber J x) + (card (Bool × dualNumber J x) +
      (card J * (200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w))) + card (intermediateFieldInProof_6 x) * s'))) (pImpl A IsOpenIsConnectedCondition) := by
  refine (submoduleGt_92 _ ?_).mul ((submoduleGt_92 (ι := addSubgroupInProof_5 J submoduleSubmonoidEnd T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((submoduleGtProd fun j => submoduleCard_16 (ι := addSubgroupInProof_5 J submoduleSubmonoidEnd T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (submoduleGtProd fun κ : intermediateFieldInProof_6 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .existsArithmeticAbelianHeights _

lemma addLeCard_9 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, CoeffSupportCondition (i + 1) (i + 1 + 1) (IsOpenIsConnectedCondition κ y) ∧ idealEqLog D (IsOpenIsConnectedCondition κ y) ≤ 2 ^ s') (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) :
    CoeffSupportCondition i (i + 2) (pImpl A IsOpenIsConnectedCondition z) ∧ idealEqLog D (pImpl A IsOpenIsConnectedCondition z) ≤ 2 ^ (card J * (2 * s) + card (intermediateFieldInProof_6 x) * s') := by
  refine ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl.mul ((SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (((polynomialLeCard_4 hA _ _).1.mono le_rfl (by omega)).mul
    (CoeffSupportCondition.inlMemInr fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [pImpl, mul_comm, submoduleInProof_165, mul_comm (adjoinEqTop _), pow_add]
  exact mulLeR_3 (mulLeR_3 (mulLeCard.trans (mul_le_mul (polynomialLeCard_4 hA _ _).2 (prodLeCard_2 fun κ => (hL ..).2)
    (valueNonneg ..) (by positivity))) _) _

lemma rangeInclusionGt (q : idealInProof_4 J x × ((Bool ⊕ T') ⊕ Fin w)) : CompCondition fun z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F => rangeInclusion etaleLam em e z q := by
  have : Nonempty (addSubgroupInProof_5 J submoduleSubmonoidEnd T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine detBoundGt e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .existsArithmeticAbelianHeights _
    | exact CompCondition.diteTrueDiteFalseGt (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
