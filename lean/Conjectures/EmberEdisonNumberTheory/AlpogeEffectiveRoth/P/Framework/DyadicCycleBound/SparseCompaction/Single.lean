module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def singleInProof_19 {l : ℕ} (L : Finset (Fin l)) (s : zMod l) : zMod l := ∑ i ∈ L, Pi.single i (s i)

lemma singleEqS_2 {l : ℕ} (s : zMod l) : singleInProof_19 univ s = s := univ_sum_single s

lemma submoduleGtSingle {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → zMod l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → zMod l} {u : (ι → F) → zMod l × Q → F} {v : (ι → F) → K → F},
      (∀ i, CompCondition (s · i)) → (∀ p, CompCondition (u · p)) → (∀ k, CompCondition (v · k)) →
      submoduleInProof_14 (129 * #L * card (zMod l × Q) + card K) fun x =>
        adjoinEqTop (∀ k, v x k = u x ((r k).1 + singleInProof_19 L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu hvImpl
    refine (submoduleGt fun k => submoduleGt_2 (hvImpl k) (hu (r k)) (hvImpl k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [singleInProof_19]
  | insert i L hi ih =>
    intro ι s u v hs hu hvImpl
    have cardBound_2 : submoduleInProof_14 (card (zMod l × Q) * 128) fun x : ι ⊕ zMod l × Q → F => adjoinEqTop (∀ p : zMod l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine submoduleInProof_40 (submoduleGt fun p : zMod l × Q => submoduleGt_10 (.existsArithmeticAbelianHeights (.inr p)) ((hs i).supportEqAlgebraMap .inl) ((hu p).supportEqAlgebraMap .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).supportEqAlgebraMap .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases aIdentity_3 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have sumMemSubmodule_2 := ih (ι := ι ⊕ zMod l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).supportEqAlgebraMap .inl) (fun _ => .existsArithmeticAbelianHeights _)
      fun k => (hvImpl k).supportEqAlgebraMap .inl
    refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 cardBound_2 sumMemSubmodule_2) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, singleInProof_19, sum_insert hi, add_comm (Pi.single i (s x i) : zMod l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma submoduleGtAdd_3 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → zMod l × Q) {s : (ι → F) → zMod l}
    {u : (ι → F) → zMod l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, CompCondition (s · i)) (hu : ∀ p, CompCondition (u · p))
    (hvImpl : ∀ k, CompCondition (v · k)) :
    submoduleInProof_14 (129 * l * card (zMod l × Q) + card K) fun x => adjoinEqTop (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [singleEqS_2, card_univ, Fintype.card_fin] using submoduleGtSingle r univ hs hu hvImpl

lemma inlGt_12 {l T : ℕ} (τ : zMod l → zMod T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → zMod l × Q) :
    subalgebraInProof_7 (card (zMod l × Q) + ((129 * l * card (zMod l × Q) + card (zMod l × Q)) +
      (129 * l * card (zMod l × Q) + card K))) fun z : zMod T → Fin l ⊕ zMod l × Q ⊕ K → F =>
      adjoinEqTop (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have hZModIdentity_58 := submoduleGtAdd_3 (ι := zMod T × ((Fin l ⊕ zMod l × Q ⊕ K) ⊕ zMod l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _
  have hZModIdentity_69 := submoduleGtAdd_3 (ι := zMod T × ((Fin l ⊕ zMod l × Q ⊕ K) ⊕ zMod l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _
  refine submoduleArg (elimGt_2 (prodGt_3 (submoduleGt_3 hZModIdentity_58 hZModIdentity_69))) le_rfl fun z => ?_
  simp only [prodIdentity, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (DyadicCycleBound.submoduleSubmoduleGt_5.sumEqCountP (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem inrGt_5 {T' l T : ℕ} (ε : zMod T' × zMod l ≃+ zMod T) (Q : Type) [Fintype Q] (S : zMod l → Prop) :
    ArgCondition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zMod T → zMod l × Q ⊕ Q × {j // S j} → F =>
      adjoinEqTop (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (zMod l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    submoduleArg (inlGt_12 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => propextExactsEq ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (zMod l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (zMod l × Q))]
  have two : ∀ a b : zMod l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have vIdentity_2 : ∀ a b : zMod l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, vIdentity_2, Subtype.forall]

end
end ArithmeticProofFramework.DyadicCycleBound
